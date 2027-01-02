#!/bin/sh
set -eu

bad_target() {
    printf '%s\n' 'linked scratch requires a leased physical checkout' >&2
    exit 2
}
bad_producer() {
    printf '%s\n' 'cannot verify the selected native scratch producer' >&2
    exit 2
}

# Only the coordinator opts into caller-managed Cargo scratch. Never take
# scripts, command arguments or cleanup policy from a handed-off checkout.
incremental=no
if [ "$#" = 2 ] && [ "$1" = --cargo-incremental ]; then
    case $2 in /*) incremental=yes; shift ;; *) bad_target ;; esac
fi

# Only the main checkout binds a tool. Scheduled runs have no mise on PATH.
[ "$#" = 1 ] || bad_target
root=$(pwd -P) || bad_target
binding=.chrono-harness/state/linked-scratch-producer
case $1 in
    --bind)
        metadata=$(command git rev-parse --absolute-git-dir) || bad_producer
        [ "$metadata" = "$root/.git" ] || bad_producer
        producer=$(command mise which chrono-host-bootstrap) || bad_producer ;;
    /*)
        [ -n "${CHRONO_PROCESS_FDS-}" ] && [ "$1" != "$root" ] || bad_target
        producer=$(command cat "$binding") || bad_producer ;;
    *) bad_target ;;
esac
case $producer in
    *'
'*) bad_producer ;;
    /*) ;;
    *) bad_producer ;;
esac

# Match the exact installer receipt on every dispatch, including after upgrades.
row=$(command grep '^chrono-host-bootstrap = ' .chrono-harness/state/tool-selection/versions.toml) || bad_producer
case $row in *'
'*) bad_producer ;; esac
version=${row#*\"}
version=${version%%\"*}
linux=${row#*sha256:}
linux=${linux%%\"*}
mac=${row##*sha256:}
mac=${mac%\"\]}
case $version in ''|*[!0-9A-Za-z.-]*) bad_producer ;; esac
case $linux$mac in *[!0-9a-f]*) bad_producer ;; esac
[ "${#linux}" = 64 ] && [ "${#mac}" = 64 ] &&
    [ "$row" = "chrono-host-bootstrap = [\"$version\", \"sha256:$linux\", \"sha256:$mac\"]" ] || bad_producer
platform=$(command uname -sm) || bad_producer
case $platform in
    'Darwin arm64')
        expected=$mac
        actual=$(command shasum -a 256 "$producer") || bad_producer ;;
    'Linux x86_64')
        expected=$linux
        actual=$(command sha256sum "$producer") || bad_producer ;;
    *) bad_producer ;;
esac
[ "${actual%% *}" = "$expected" ] || bad_producer

if [ "$1" = --bind ]; then
    temporary=$(command mktemp "$binding.XXXXXXXX") || bad_producer
    if printf '%s\n' "$producer" | command tee "$temporary" >/dev/null &&
        command mv -f "$temporary" "$binding"; then
        exit 0
    fi
    command rm -f "$temporary" || :
    bad_producer
fi

# Worktree holds both leases. Select no programs or settings from the target.
cd -P "$1" && [ "$(pwd -P)" = "$1" ] || bad_target
command "$producer" native-scratch maintain-legacy 86400 || exit "$?"
command "$producer" native-scratch maintain 86400

[ "$incremental" = yes ] || exit 0

physical_id() {
    case $platform in
        'Darwin arm64') command stat -f %d:%i "$1" ;;
        'Linux x86_64') command stat -c %d:%i "$1" ;;
    esac
}

# Worktree excludes active checkouts and holds both leases. Additional
# readers, nested repositories, links and recent writes veto this cache.
reclaim_incremental() (
    checkout=$1
    cache=$2
    dir=$cache/debug/incremental
    command test -d "$dir" || exit 0
    (cd -P "$dir" && [ "$(pwd -P)" = "$checkout/$dir" ]) || bad_target
    origin=$(physical_id .)
    identity=$(physical_id "$dir")
    [ "${origin%:*}" = "${identity%:*}" ] || exit 0
    for marker in "$cache/CACHEDIR.TAG" "$cache/debug/.cargo-lock"; do
        command test -f "$marker" || exit 0
        if command test -L "$marker"; then exit 0; fi
    done
    case $platform in
        'Darwin arm64') tag=$(command shasum -a 256 "$cache/CACHEDIR.TAG") ;;
        'Linux x86_64') tag=$(command sha256sum "$cache/CACHEDIR.TAG") ;;
    esac
    # Exact Cargo cache signature and producer, including its explanatory lines.
    [ "${tag%% *}" = 6d9d1d216e0f83abc5e5662ca62c92b4f23009466b54fa27321a69acdb778bb2 ] || exit 0
    owner=$(command git -C "$dir" rev-parse --show-toplevel)
    [ "$owner" = "$checkout" ] || exit 0
    tracked=$(command git --literal-pathspecs ls-files --cached --with-tree=HEAD -- "$dir")
    [ -z "$tracked" ] || exit 0
    # Include Cargo's build lock files and executables in the reader check.
    result=0
    readers=$(command lsof -nP +D "$cache/debug" 2>&1) || result=$?
    if [ "$result" = 0 ]; then exit 0; fi
    if [ "$result" != 1 ] || [ -n "$readers" ]; then
        printf '%s\n' 'cannot verify Cargo readers' >&2
        exit 2
    fi
    cd -P "$dir" && [ "$(pwd -P)" = "$checkout/$dir" ] || bad_target
    veto=$(command find . -xdev \( -type l -o -name .git -o ! -mmin +1440 -o ! -cmin +1440 \) -print)
    [ -z "$veto" ] || exit 0
    [ "$identity" = "$(physical_id .)" ] || bad_target
    # Never clean the whole target. Failure executables and linked metadata
    # remain recoverable, as do lock files and any unknown entries.
    pattern='./[a-zA-Z0-9_]+-[a-z0-9]+/s-[a-z0-9]+-[a-z0-9]+-[a-z0-9]+/([a-z0-9]+[.](o|pre-lto[.]bc)|(dep-graph|query-cache|work-products|thin-lto-past-keys)[.]bin)'
    case $platform in
        'Darwin arm64') set -- -E . ;;
        'Linux x86_64') set -- . -regextype posix-extended ;;
    esac
    set -- "$@" -xdev -type f -links 1 -mmin +1440 -cmin +1440 -regex "$pattern"
    removed=$(command find "$@" -delete -print)
    # BSD find can print a match even when unlink failed.
    remaining=$(command find "$@" -print)
    if [ -n "$remaining" ]; then
        printf '%s\n' 'incremental files remain after cleanup' >&2
        exit 2
    fi
    # The matching alphabet excludes whitespace and glob characters.
    count=0
    for file in $removed; do count=$((count + 1)); done
    printf 'cargo incremental files removed %s in %s\n' "$count" "$cache"
)

# Only inspect immediate numbered task directories. The restricted alphabet
# makes the result safe to split even when the checkout path contains spaces.
reclaim_tasks() {
    linked_root=$1
    parent=$2
    suffix=$3
    pattern=$4
    command test -d "$parent" || return 0
    if command test -L "$parent"; then bad_target; fi
    case $platform in
        'Darwin arm64') set -- -E "$parent" ;;
        'Linux x86_64') set -- "$parent" -regextype posix-extended ;;
    esac
    tasks=$(command find "$@" -mindepth 1 -maxdepth 1 -type d -regex "$pattern" -print)
    for task in $tasks; do
        reclaim_incremental "$linked_root" "$task$suffix"
    done
}

reclaim_incremental "$1" target/native-cargo
reclaim_incremental "$1" target
reclaim_tasks "$1" .chrono-harness/state /target '[.]chrono-harness/state/[0-9]+-[a-zA-Z0-9_-]+'
reclaim_tasks "$1" target '' 'target/[0-9]+-[a-zA-Z0-9_-]+'
