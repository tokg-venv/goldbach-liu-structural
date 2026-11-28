#!/bin/bash
# Commit and push only if the build succeeds and the audit passes.
# Written after a round committed a tree whose build failed: the script had
# run the build but did not condition the commit on it.
set -e
cd "$(dirname "$0")"
cd paper
export PATH="$HOME/.elan/bin:$PATH"
LAKE_JOBS=6 lake build
cd ..
python3 audit_all.py
cd "$(dirname "$0")/.."
git add -A lean/
git -c user.name=tokg-venv -c user.email=zcai7675@gmail.com commit -q -F "$1"
git push -q origin main
echo PUSHED