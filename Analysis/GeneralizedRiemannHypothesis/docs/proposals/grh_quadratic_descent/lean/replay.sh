#!/bin/sh
# Invoke with 'lake env sh /absolute/path/to/lean/replay.sh' in the pinned project.
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
modules="QuadraticChart RootEvaluation CoverSpecialization RootNormTransport FixedCoefficients OrbitPacket"
for name in $modules
do
    lean --root="$src" -o "$out/$name.olean" "$src/$name.lean"
done
for name in $modules
do
    leanchecker -v "$name"
done
