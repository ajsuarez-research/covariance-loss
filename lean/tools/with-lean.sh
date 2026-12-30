#!/usr/bin/env bash
# Run a command with the pinned official Lean toolchain first on PATH.
#
#   pixi run --locked bash tools/with-lean.sh lake build
#
# The toolchain is the official Lean release archive for this platform. It is unpacked inside this
# project after its SHA-256 has been compared with the pin below. Nothing is installed elsewhere.
# LEAN_TOOLCHAIN_DIR moves the installation. LEAN_TOOLCHAIN_ARCHIVE names a copy of the archive that
# is already on this computer. The checksum is verified in both cases.
set -euo pipefail
VERSION=4.37.1
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64)
    NAME="lean-$VERSION-linux"
    SHA256=dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1 ;;
  Darwin-arm64)
    NAME="lean-$VERSION-darwin_aarch64"
    SHA256=0df6123af7fc756bd9f5688afebf700f1bf6412d997e581b27e341afb45c8a75 ;;
  *)
    echo "with-lean.sh: no toolchain is pinned for $(uname -s) on $(uname -m)" >&2; exit 2 ;;
esac
URL="https://github.com/leanprover/lean4/releases/download/v$VERSION/$NAME.tar.zst"
HERE="$(cd "$(dirname "$0")/.." && pwd)"
PREFIX="${LEAN_TOOLCHAIN_DIR:-$HERE/.toolchain}"
STAMP="$PREFIX/$NAME.sha256"
if [ ! -x "$PREFIX/$NAME/bin/lean" ] || [ "$(cat "$STAMP" 2>/dev/null)" != "$SHA256" ]; then
  mkdir -p "$PREFIX"
  ARCHIVE="${LEAN_TOOLCHAIN_ARCHIVE:-$PREFIX/$NAME.tar.zst}"
  [ -f "$ARCHIVE" ] || curl -fL --retry 3 -o "$ARCHIVE" "$URL"
  echo "$SHA256  $ARCHIVE" | sha256sum -c - >&2
  rm -rf "$PREFIX/$NAME" "$PREFIX/$NAME.partial"
  mkdir "$PREFIX/$NAME.partial"
  zstd -dc "$ARCHIVE" | tar -xf - -C "$PREFIX/$NAME.partial"
  mv "$PREFIX/$NAME.partial/$NAME" "$PREFIX/$NAME"
  rmdir "$PREFIX/$NAME.partial"
  printf '%s\n' "$SHA256" > "$STAMP"
fi
export PATH="$PREFIX/$NAME/bin:$PATH"
exec "$@"
