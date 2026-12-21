#!/usr/bin/env bash
# Publishes the build outputs of a master build as assets of the GitHub release `build-cache`,
# for `fetch.sh`. Run by CI from the repository root after a full (kernel-checked) build of
# master; never run it after a `-Kfast=1` build. Needs `gh` with a token that can write
# releases (GH_TOKEN), `tar`, `zstd`, `split` and `sha256sum`.
#
# Usage: scripts/build-cache/publish.sh <commit>
#
# The archive holds `<Package>/.lake/build` for this package and for its three sibling
# dependencies, split into parts below GitHub's 2 GiB limit per asset, plus a manifest
# `build-<commit>.sha256` listing the parts with their checksums. Only the newest KEEP
# commits keep their assets.
set -euo pipefail

commit=${1:?usage: publish.sh <commit>}
repo=${GITHUB_REPOSITORY:?GITHUB_REPOSITORY is not set}
tag=build-cache
keep=${KEEP:-40}
part_size=${PART_SIZE:-1900m}

stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT

# Pack `Categorification/.lake/build` and `<Dep>/.lake/build` for each sibling dependency.
mkdir -p "$stage/out"
name="build-$commit.tar.zst"
tar -cf - --transform 's,^\.lake/build,Categorification/.lake/build,' .lake/build \
    -C .lake/packages LieLean/.lake/build StringDiagrams/.lake/build DG/.lake/build \
  | zstd -T0 -q -c \
  | split -b "$part_size" -d -a 2 - "$stage/out/$name."
(cd "$stage/out" && sha256sum "$name".* > "build-$commit.sha256")
ls -l "$stage/out"

# Upload.
if ! gh release view "$tag" --repo "$repo" >/dev/null 2>&1; then
  gh release create "$tag" --repo "$repo" --prerelease --title "Build cache" \
    --notes "Build outputs of master commits, for scripts/build-cache/fetch.sh." >/dev/null
fi
gh release upload "$tag" --repo "$repo" --clobber "$stage"/out/*

# Prune: keep the assets of the newest `keep` commits.
release_id=$(gh api "repos/$repo/releases/tags/$tag" --jq .id)
assets=$(mktemp)
page=1
while :; do
  n=$(gh api "repos/$repo/releases/$release_id/assets?per_page=100&page=$page" \
    --jq '.[] | "\(.id) \(.created_at) \(.name)"' | tee -a "$assets" | wc -l)
  [ "$n" -lt 100 ] && break
  page=$((page + 1))
done
old=$(grep -E ' build-[0-9a-f]+\.sha256$' "$assets" | sort -k2 -r | tail -n +"$((keep + 1))" \
  | sed -E 's/.* build-([0-9a-f]+)\.sha256$/\1/')
for c in $old; do
  grep -E " build-$c\." "$assets" | while read -r id _ asset; do
    echo "Deleting $asset"
    gh api -X DELETE "repos/$repo/releases/assets/$id"
  done
done
rm -f "$assets"
