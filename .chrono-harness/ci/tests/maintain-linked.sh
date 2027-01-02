#!/bin/sh
set -eu

# Exercise the deployed adapter with in-shell doubles at command boundaries.
exercise() (
    scenario=$1
    coordinator='/project with spaces'
    linked='/task with spaces/*'
    tool='/opt/tools with spaces/chrono-host-bootstrap'
    receipt=.chrono-harness/state/linked-scratch-producer
    linux=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
    mac=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
    here=$coordinator
    expected_cache=target/native-cargo
    case $scenario in
        cargo_nested|cargo_empty|cargo_linux) expected_cache=.chrono-harness/state/123-a_test/target ;;
        cargo_numbered|cargo_target_linux|cargo_no_state|cargo_numbered_busy) expected_cache=target/234-a_task-native ;;
    esac
    tag=6d9d1d216e0f83abc5e5662ca62c92b4f23009466b54fa27321a69acdb778bb2
    CHRONO_PROCESS_FDS=202,203
    export CHRONO_PROCESS_FDS
    set -- "$linked"
    case $scenario in
        bind*) set -- --bind; unset CHRONO_PROCESS_FDS ;;
        no_lock) unset CHRONO_PROCESS_FDS ;;
        no_path) set -- ;;
        relative) set -- relative ;;
        extra) set -- "$linked" another ;;
        self) set -- "$coordinator" ;;
        cargo_*) set -- --cargo-incremental "$linked" ;;
    esac
    pwd() {
        [ "$#" = 1 ] && [ "$1" = -P ] || exit 90
        printf '%s\n' "$here"
    }
    cd() {
        if [ "$2" = "$expected_cache/debug/incremental" ]; then
            [ "$here" = "$linked" ] && [ "$1" = -P ] || exit 111
            here="$linked/$2"
            if [ "$scenario" = cargo_alias ]; then here=/elsewhere; fi
            return
        fi
        [ "$#" = 2 ] && [ "$1" = -P ] && [ "$2" = "$linked" ] || exit 91
        if [ "$scenario" = gone ]; then return 1; fi
        here=$linked
        if [ "$scenario" = alias ]; then here=/replacement; fi
    }
    command() {
        if [ "$1" = tee ]; then
            [ "$#" = 2 ] && [ "$2" = "$receipt.test" ] || exit 92
            IFS= read -r input && [ "$input" = "$tool" ] || exit 93
            if [ "$scenario" = bind_write_error ]; then return 4; fi
        fi
        if IFS= read -r input || [ -n "$input" ]; then exit 94; fi
        case $1 in
            git)
                if [ "$here" = "$linked" ]; then
                    case "$*" in
                        "git -C $expected_cache/debug/incremental rev-parse --show-toplevel")
                            printf '%s\n' "$linked" ;;
                        "git --literal-pathspecs ls-files --cached --with-tree=HEAD -- $expected_cache/debug/incremental")
                            case $scenario in
                                cargo_git_error) return 22 ;;
                                cargo_tracked) printf 'tracked.o\n' ;;
                            esac ;;
                        *) exit 112 ;;
                    esac
                    return 0
                fi
                [ "$*" = 'git rev-parse --absolute-git-dir' ] || exit 95
                if [ "$scenario" = bind_linked ]; then printf '/other/.git/worktrees/task\n'
                else printf '%s/.git\n' "$coordinator"; fi ;;
            mise)
                [ "$*" = 'mise which chrono-host-bootstrap' ] || exit 96
                if [ "$scenario" = bind_missing ]; then return 1; fi
                printf '%s\n' "$tool" ;;
            cat)
                [ "$#" = 2 ] && [ "$2" = "$receipt" ] || exit 97
                case $scenario in
                    unbound) return 1 ;;
                    local) printf './chrono-host-bootstrap\n'; return ;;
                    ambiguous) printf '/other\n' ;;
                esac
                printf '%s\n' "$tool" ;;
            grep)
                [ "$here" = "$coordinator" ] && [ "$#" = 3 ] &&
                    [ "$2" = '^chrono-host-bootstrap = ' ] &&
                    [ "$3" = .chrono-harness/state/tool-selection/versions.toml ] || exit 98
                row="chrono-host-bootstrap = [\"0.2.2\", \"sha256:$linux\", \"sha256:$mac\"]"
                case $scenario in
                    no_receipt) return 1 ;;
                    duplicate) printf '%s\n' "$row" ;;
                    malformed) printf 'chrono-host-bootstrap = []\n'; return ;;
                esac
                printf '%s\n' "$row" ;;
            uname)
                [ "$*" = 'uname -sm' ] || exit 99
                case $scenario in
                    linux|cargo_linux|cargo_target_linux) printf 'Linux x86_64\n' ;;
                    unsupported) printf 'Linux aarch64\n' ;;
                    *) printf 'Darwin arm64\n' ;;
                esac ;;
            shasum|sha256sum)
                if [ "$here" = "$linked" ]; then
                    hash='shasum -a 256'
                    if [ "$scenario" = cargo_linux ] || [ "$scenario" = cargo_target_linux ]; then hash=sha256sum; fi
                    [ "$*" = "$hash $expected_cache/CACHEDIR.TAG" ] || exit 113
                    if [ "$scenario" = cargo_foreign ]; then tag=$mac; fi
                    printf '%s  %s\n' "$tag" "$expected_cache/CACHEDIR.TAG"
                    return
                fi
                [ "$here" = "$coordinator" ] || exit 100
                if [ "$scenario" = linux ] || [ "$scenario" = cargo_linux ] || [ "$scenario" = cargo_target_linux ]; then
                    [ "$1" = sha256sum ] || exit 101
                    sum=$linux
                else
                    [ "$#" = 4 ] && [ "$1 $2 $3" = 'shasum -a 256' ] || exit 102
                    shift 2
                    sum=$mac
                fi
                [ "$#" = 2 ] && [ "$2" = "$tool" ] || exit 103
                case $scenario in
                    missing) return 1 ;;
                    bind_mismatch|replacement) sum=$linux ;;
                esac
                printf '%s  %s\n' "$sum" "$2" ;;
            mktemp)
                [ "$*" = "mktemp $receipt.XXXXXXXX" ] || exit 104
                printf '%s.test\n' "$receipt" ;;
            tee) printf '%s\n' "$tool" ;;
            mv)
                [ "$*" = "mv -f $receipt.test $receipt" ] || exit 105
                if [ "$scenario" = bind_rename_error ]; then return 1; fi
                printf 'published\n' ;;
            rm)
                [ "$*" = "rm -f $receipt.test" ] || exit 106
                printf 'discarded\n' ;;
            "$tool")
                [ "$#" = 4 ] && [ "$2" = native-scratch ] && [ "$4" = 86400 ] &&
                    [ "$here" = "$linked" ] && [ "$CHRONO_PROCESS_FDS" = 202,203 ] || exit 107
                case $3 in
                    maintain-legacy)
                        if [ "$scenario" = legacy_failure ]; then printf 'legacy failed\n' >&2; return 17; fi
                        printf 'legacy done\n' ;;
                    maintain)
                        case $scenario in
                            linux|success|cargo_*) printf 'removed 1\n' ;;
                            retained) printf 'removed 0\n' ;;
                            failed) printf 'producer failed\n' >&2; return 18 ;;
                            *) exit 108 ;;
                        esac ;;
                    *) exit 109 ;;
                esac ;;
            test)
                case "$*" in
                    "test -d .chrono-harness/state") [ "$scenario" != cargo_no_state ] || return 1 ;;
                    "test -d target") [ "$scenario" != cargo_nested ] || return 1 ;;
                    "test -L target") [ "$scenario" = cargo_target_alias ] || return 1 ;;
                    "test -L .chrono-harness/state") return 1 ;;
                    "test -d $expected_cache/debug/incremental"|"test -f $expected_cache/debug/.cargo-lock"|"test -f $expected_cache/CACHEDIR.TAG") return 0 ;;
                    "test -d "*/debug/incremental|"test -L $expected_cache/CACHEDIR.TAG"|"test -L $expected_cache/debug/.cargo-lock") return 1 ;;
                    *) exit 114 ;;
                esac ;;
            stat)
                format=-f
                if [ "$scenario" = cargo_linux ] || [ "$scenario" = cargo_target_linux ]; then format=-c; fi
                [ "$2" = "$format" ] && [ "$3" = %d:%i ] || exit 115
                case $4 in
                    .)
                        case $here in
                            "$linked") printf '1:100\n' ;;
                            *) if [ "$scenario" = cargo_changed ]; then printf '1:201\n'
                               else printf '1:200\n'; fi ;;
                        esac ;;
                    "$expected_cache/debug/incremental")
                        if [ "$scenario" = cargo_volume ]; then printf '2:200\n'
                        else printf '1:200\n'; fi ;;
                    *) exit 116 ;;
                esac ;;
            lsof)
                [ "$*" = "lsof -nP +D $expected_cache/debug" ] || exit 117
                case $scenario in
                    cargo_busy|cargo_numbered_busy) printf 'reader\n' ;;
                    cargo_probe_error) printf 'unreadable\n' >&2; return 1 ;;
                    *) return 1 ;;
                esac ;;
            find)
                prefix='find -E .'
                tasks_prefix='find -E .chrono-harness/state'
                target_prefix="find -E target"
                if [ "$scenario" = cargo_linux ] || [ "$scenario" = cargo_target_linux ]; then
                    prefix='find . -regextype posix-extended'
                    tasks_prefix='find .chrono-harness/state -regextype posix-extended'
                    target_prefix="find target -regextype posix-extended"
                fi
                if [ "$here" = "$linked" ]; then
                    if [ "$*" = "$target_prefix -mindepth 1 -maxdepth 1 -type d -regex target/[0-9]+-[a-zA-Z0-9_-]+ -print" ]; then
                        [ "$scenario" != cargo_target_error ] || return 26
                        printf "target/234-a_task-native\n"
                        return
                    fi
                    [ "$*" = "$tasks_prefix -mindepth 1 -maxdepth 1 -type d -regex [.]chrono-harness/state/[0-9]+-[a-zA-Z0-9_-]+ -print" ] || exit 120
                    printf '.chrono-harness/state/123-a_test\n'
                    return
                fi
                [ "$here" = "$linked/$expected_cache/debug/incremental" ] || exit 118
                case "$*" in
                    "find . -xdev "*"-name .git "*" ! -mmin +1440 "*" ! -cmin +1440 "*)
                        case $scenario in
                            cargo_recent) printf './recent\n' ;;
                            cargo_scan_error) return 24 ;;
                        esac ;;
                    "$prefix -xdev -type f -links 1 -mmin +1440 -cmin +1440 -regex "*"-delete -print")
                        [ "$scenario" != cargo_delete_error ] || return 25
                        [ "$scenario" != cargo_empty ] || return 0
                        printf './a.o\n./b.o\n' ;;
                    "$prefix -xdev -type f -links 1 -mmin +1440 -cmin +1440 -regex "*" -print")
                        if [ "$scenario" = cargo_remaining ]; then printf './a.o\n'; fi ;;
                    *) exit 119 ;;
                esac ;;
            *) exit 110 ;;
        esac
    }
    . ./.chrono-harness/maintain-linked.sh
)

check() {
    actual=$(
        {
            result=0
            error=$(exercise "$1" </dev/null 2>&1 >&3) || result=$?
            printf '|%s|%s' "$result" "$error"
        } 3>&1
    )
    expected="${3:+$3
}|$2|$4"
    if [ "$actual" != "$expected" ]; then
        printf '%s expected "%s", got "%s"\n' "$1" "$expected" "$actual" >&2
        exit 1
    fi
}

bad='cannot verify the selected native scratch producer'
check bind 0 published ''
check bind_write_error 2 discarded "$bad"
check bind_rename_error 2 discarded "$bad"
for invalid in unbound local ambiguous unsupported no_receipt duplicate malformed missing replacement bind_missing bind_linked bind_mismatch; do
    check "$invalid" 2 '' "$bad"
done
for invalid in no_lock no_path relative extra self gone alias; do
    check "$invalid" 2 '' 'linked scratch requires a leased physical checkout'
done
check success 0 'legacy done
removed 1' ''
check linux 0 'legacy done
removed 1' ''
check retained 0 'legacy done
removed 0' ''
check legacy_failure 17 '' 'legacy failed'
check failed 18 'legacy done' 'producer failed'

native='legacy done
removed 1'
check cargo_prune 0 "$native
cargo incremental files removed 2 in target/native-cargo" ''
check cargo_nested 0 "$native
cargo incremental files removed 2 in .chrono-harness/state/123-a_test/target" ''
check cargo_linux 0 "$native
cargo incremental files removed 2 in .chrono-harness/state/123-a_test/target" ''
check cargo_empty 0 "$native
cargo incremental files removed 0 in .chrono-harness/state/123-a_test/target" ''
for protected in foreign tracked volume busy recent; do
    check "cargo_$protected" 0 "$native" ''
done
check cargo_probe_error 2 "$native" 'cannot verify Cargo readers'
check cargo_git_error 22 "$native" ''
check cargo_scan_error 24 "$native" ''
check cargo_delete_error 25 "$native" ''
check cargo_remaining 2 "$native" 'incremental files remain after cleanup'
check cargo_alias 2 "$native" 'linked scratch requires a leased physical checkout'
check cargo_changed 2 "$native" 'linked scratch requires a leased physical checkout'
for target_case in cargo_numbered cargo_target_linux cargo_no_state; do
    check "$target_case" 0 "$native
cargo incremental files removed 2 in target/234-a_task-native" ''
done
check cargo_numbered_busy 0 "$native" ''
check cargo_target_error 26 "$native
cargo incremental files removed 2 in target/native-cargo" ''
check cargo_target_alias 2 "$native
cargo incremental files removed 2 in target/native-cargo" 'linked scratch requires a leased physical checkout'
