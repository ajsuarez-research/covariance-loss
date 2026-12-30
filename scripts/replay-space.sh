#!/usr/bin/env bash
# Reassess free space after the mathlib download, build and audit. This
# runs only on a fresh GitHub-hosted Linux VM, before the kernel replay.
set -euo pipefail
[[ "${GITHUB_ACTIONS:-}" == true && "${RUNNER_ENVIRONMENT:-}" == github-hosted && "${RUNNER_OS:-}" == Linux ]] || exit 0
df -h .
free -h
mem=$(awk '/^(MemTotal|SwapTotal):/ {total += $2} END {print int(total / 1048576)}' /proc/meminfo)
available=$(df -B1 --output=avail "$RUNNER_TEMP" | tail -1)
# Keep 8 GiB for the 4 GB export, checker files and site archive.
extra=$((available / 1073741824 - 8))
if (( extra > 24 - mem )); then extra=$((24 - mem)); fi
if (( extra > 0 )); then
  swap=$(mktemp "$RUNNER_TEMP/lean-replay.XXXXXXXX")
  sudo fallocate -l "${extra}G" "$swap"
  sudo mkswap "$swap"
  sudo swapon "$swap"
  df -h .
  free -h
fi
