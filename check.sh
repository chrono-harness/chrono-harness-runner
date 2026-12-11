#!/usr/bin/env bash
set -euo pipefail
case ${BASH_VERSINFO[5]} in
  arm64-apple-darwin*|aarch64-apple-darwin*) platform=macos-aarch64 ;;
  x86_64-*-linux*) platform=linux-x86_64 ;;
  aarch64-*-linux*) platform=linux-aarch64 ;;
  *) echo "Unsupported maintenance platform ${BASH_VERSINFO[5]}" >&2; exit 2 ;;
esac
exec "$(dirname "$0")/.chrono-harness/runner-check/bin/$platform" --checkout-entry "${BASH_VERSINFO[5]}" "$0" "$@"
