#!/usr/bin/env bash
# Downloads prebuilt build outputs of categorification-lean and of its sibling dependencies
# (lie-lean, string-diagrams-lean, dg-lean), published by CI for recent commits of `master`.
# Mathlib's outputs come from `lake exe cache get` as usual.
#
# Usage, from the root of a Lake project that requires categorification-lean (after
# `lake exe cache get`, so that the dependencies are checked out), or from a checkout of
# categorification-lean itself:
#
#   path/to/fetch.sh [project-root]
#
# Needs bash, curl, tar, zstd and sha256sum or shasum. Lake checks every downloaded output
# against its trace, so outputs that do not match the checked-out sources are rebuilt, never
# used. A dependency checked out at another revision than categorification-lean pins is
# skipped.
set -euo pipefail

root=$(cd "${1:-.}" && pwd)
base=${BUILD_CACHE_URL:-https://github.com/apellis/categorification-lean/releases/download/build-cache}
deps="LieLean StringDiagrams DG"

if [ -d "$root/.lake/packages/Categorification" ]; then
  pkg="$root/.lake/packages/Categorification"
elif grep -q '^package Categorification' "$root/lakefile.lean" 2>/dev/null; then
  pkg="$root"
else
  echo "No categorification-lean checkout found under $root." >&2
  echo "Run this from a project that requires it, after 'lake exe cache get'." >&2
  exit 1
fi
packages="$root/.lake/packages"

for tool in curl tar zstd; do
  command -v "$tool" >/dev/null || { echo "fetch.sh needs '$tool'." >&2; exit 1; }
done
if command -v sha256sum >/dev/null; then sha=(sha256sum); else sha=(shasum -a 256); fi

tmp=$(mktemp -d "$root/.lake/build-cache.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

# The cache of the checked-out commit, or of the newest of its 50 predecessors that differs
# from it only in Markdown files (CI skips the build for documentation-only commits).
head=$(git -C "$pkg" rev-parse HEAD)
found=
for c in $(git -C "$pkg" rev-list -n 50 HEAD 2>/dev/null || echo "$head"); do
  if [ "$c" != "$head" ] && ! git -C "$pkg" diff --quiet "$c" "$head" -- . ':(exclude)*.md'; then
    break
  fi
  if curl -fsSL -o "$tmp/manifest" "$base/build-$c.sha256" 2>/dev/null; then
    found=$c
    break
  fi
done
if [ -z "$found" ]; then
  echo "No build cache for categorification-lean $head (only recent master commits have one)." >&2
  exit 1
fi
echo "Using the build cache of categorification-lean $found."

# Download and check the parts.
while read -r _ part; do
  echo "Downloading $part"
  curl -fsSL --retry 3 -o "$tmp/$part" "$base/$part"
done < "$tmp/manifest"
(cd "$tmp" && "${sha[@]}" -c manifest >/dev/null) || { echo "Checksum mismatch." >&2; exit 1; }

# Unpack, then move each package's outputs into place.
mkdir "$tmp/x"
while read -r _ part; do cat "$tmp/$part"; done < "$tmp/manifest" | zstd -dc | tar -xf - -C "$tmp/x"

pinned() {  # the revision of $1 in categorification-lean's manifest
  awk -v n="\"$1\"" '
    /"rev":/ { gsub(/[",]/, "", $2); rev = $2 }
    /"name":/ { gsub(/,/, "", $2); if ($2 == n) { print rev; exit } }
  ' "$pkg/lake-manifest.json"
}

install() {  # install outputs of package $1 into directory $2
  rm -rf "$2/.lake/build"
  mkdir -p "$2/.lake"
  mv "$tmp/x/$1/.lake/build" "$2/.lake/build"
  echo "Installed $1 outputs in $2/.lake/build"
}

install Categorification "$pkg"
for dep in $deps; do
  dir="$packages/$dep"
  if [ ! -d "$dir" ]; then
    echo "Skipping $dep: not checked out at $dir." >&2
  elif [ "$(git -C "$dir" rev-parse HEAD)" != "$(pinned "$dep")" ]; then
    echo "Skipping $dep: checked out at another revision than categorification-lean pins." >&2
  else
    install "$dep" "$dir"
  fi
done
