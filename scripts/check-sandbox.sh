#!/usr/bin/env bash
# Test the actual sandbox and Lean kernel before starting the full build.
set -euo pipefail
[[ $RUNNER_ENVIRONMENT == github-hosted && $RUNNER_OS == Linux ]]
cd lean
src=$PWD
replay=$src/rebuilt/replay
mkdir -p "$replay"
cp tools/replay.toml "$replay/pixi.toml"
cp tools/replay.lock "$replay/pixi.lock"
pixi install --locked --manifest-path "$replay/pixi.toml" -e kernels
prefix=$replay/.pixi/envs/kernels
check_binary() {
    (cd "$1" && sha256sum -c - <<'PINS'
7afe63a2e677541e647aa3d86b20bc7af808ab42311dabf3d60575e8c886ff05  bin/bwrap
ec6d668d31ed890d166e01ab9d4ceec9d6f91e7e4fb250fbc01c510084b5ebe7  lib/libcap.so.2
PINS
    )
}
check_binary "$prefix"
export COMPARATOR_BWRAP=$prefix/bin/bwrap
probe() {
    "$COMPARATOR_BWRAP" --ro-bind / / --unshare-all --die-with-parent --new-session -- /usr/bin/true
}
if ! probe; then
    # Ubuntu can restrict user namespaces. Grant them to this verified copy
    # of Bubblewrap for the lifetime of the disposable runner only.
    [[ $(cat /proc/sys/kernel/apparmor_restrict_unprivileged_userns) == 1 ]]
    dest=/opt/lean-replay-0.13.1
    [[ ! -e $dest && ! -L $dest ]]
    sudo install -d -o root -g root -m 0755 "$dest" "$dest/bin" "$dest/lib"
    sudo install -o root -g root -m 0755 "$prefix/bin/bwrap" "$dest/bin/bwrap"
    sudo install -o root -g root -m 0644 "$prefix/lib/libcap.so.2" "$dest/lib/libcap.so.2"
    check_binary "$dest"
    sudo /usr/sbin/apparmor_parser -a -K <<'PROFILE'
abi <abi/4.0>,
include <tunables/global>
profile lean-replay-bwrap /opt/lean-replay-0.13.1/bin/bwrap flags=(unconfined) {
  userns,
}
PROFILE
    export COMPARATOR_BWRAP=$dest/bin/bwrap
    probe
fi
printf 'COMPARATOR_BWRAP=%s\n' "$COMPARATOR_BWRAP" >> "$GITHUB_ENV"
pixi run --locked toolchain
smoke=$(mktemp -d "$RUNNER_TEMP/lean-smoke.XXXXXXXX")
trap 'rm -rf -- "$smoke"' EXIT
cp lean-toolchain "$smoke/"
cat > "$smoke/lakefile.toml" <<'LAKE'
name = "SandboxTest"
version = "0.1.0"
defaultTargets = ["SandboxTest"]
[[lean_lib]]
name = "SandboxTest"
LAKE
cat > "$smoke/SandboxTest.lean" <<'LEAN'
prelude
import Init.Prelude
theorem identityTest (p : Prop) (h : p) : p := h
LEAN
pixi run --locked --manifest-path "$replay/pixi.toml" -e kernels bash -ec '
    cd "$1"
    bash "$2/tools/with-lean.sh" lake build
    bash "$2/tools/with-lean.sh" lake check
' smoke "$smoke" "$src"
