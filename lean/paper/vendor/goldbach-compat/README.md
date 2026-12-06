# Prime number theorem compatibility with grh-compact

Lake builds the Goldbach support libraries from the `upstream` Git submodule. From the repository root run `git submodule update --init --depth 1 lean/paper/vendor/goldbach-compat/upstream` after cloning. The fixed upstream commit is `24490c2ab7787238f816d771c9176411dcbda503`.

Both Wiener’s finite difference and a grh-compact algebraic construction use the global name `nabla`. The local Wiener source changes each whole-word occurrence to `wienerForwardDifference`. Its statements and proof bodies otherwise reproduce the pinned source. The sibling modules resolve directly to the submodule. From this directory run `python3 verify_source.py` to check the original SHA-256 and the complete renamed source. The local file retains the upstream Apache-2.0 license. [Upstream verification procedure](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/verification/join-grh.py)
