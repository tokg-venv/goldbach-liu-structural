# Lean formalization of the Li–Liu residual operator

## Pinned dependencies

| Dependency | Version or commit | Location and setup |
|---|---|---|
| Lean and Lake | `leanprover/lean4:v4.35.0` | Elan reads [lean-toolchain](lean-toolchain). |
| `grh-lean`, including the Lake package `GRH` | `72fead102f663d5c7a407964a13dc0cf9d977207` | Clone into `lean/grh-lean`. Paper builds against `lean/grh-lean/grh-compact`. The sibling `grh` checkout supplies the Mathlib path. |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` | Materialize in `lean/grh-lean/grh/.lake/packages/mathlib`. |
| `conditionalGoldbach` | `c55db645f3b4aed00374fe4aa1fcee2428c88c4b` | Lake fetches `subfish-zhou/conditional-goldbach-lean` and loads `formalization`. |
| `goldbachUnconditional` | `56090686f4dcc16147ea74548d52184b2cfa89cb` | Lake fetches `RaymondVoldemortFu/li-liu-spectral-hypotheses-lean` and loads `WithGRH435`. The sibling `Analytic435` supplies `goldbachSpectralAnalytic` from the same commit. |
| `goldbach` compatibility package | Upstream `24490c2ab7787238f816d771c9176411dcbda503` | Paper uses `vendor/goldbach-compat`. Initialize its `upstream` Git submodule, which points to `subfish-zhou/goldbach-lean`. |

Lake also fetches the pinned transitive packages `LeanArchitect` (at
`9f3bb53916b9d6fa05b7777389e1844f82b1c9a6`), `Cli`, `batteries`, `Qq`,
`aesop`, `proofwidgets`, `importGraph`, `LeanSearchClient` and `plausible`.
Use the committed [Lake manifest](lake-manifest.json) and
[dependency paths](lakefile.toml).

## Build from a fresh checkout

Use Git, curl, Python 3, a C toolchain and Elan. On Debian or Ubuntu the
system packages are `git curl python3 build-essential`. For a machine without
Elan, use the installer below.

```sh
curl -fsSL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
```

Run the following from the root of the cloned repository.

```sh
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.35.0

git submodule update --init --recursive
git submodule status -- lean/paper/vendor/goldbach-compat/upstream
python3 lean/paper/vendor/goldbach-compat/verify_source.py

git clone https://github.com/lsernau/grh-lean.git lean/grh-lean
git -C lean/grh-lean checkout --detach 72fead102f663d5c7a407964a13dc0cf9d977207
(cd lean/grh-lean/grh && lake exe cache get)
git -C lean/grh-lean/grh/.lake/packages/mathlib rev-parse HEAD

(cd lean/paper && lean --version && lake --version && lake build)
python3 lean/audit_all.py
```

For an existing `lean/grh-lean` checkout, verify its commit and resume at the
cache step. The Mathlib check should print
`56a005855ea17e0b0958f73ec801ae140b0a1679`. If the cache download fails, confirm
that Mathlib was checked out at that hash and build locally with `lake build`
in `lean/paper`. The Paper build compiles the `grh-compact` modules it imports.
For standalone GRH validation, run `lake build` in each of
`lean/grh-lean/grh` and `lean/grh-lean/grh-compact`.

### Missing submodule or imported proof artifacts

- A leading `-` from `git submodule status` means the upstream checkout is
  uninitialized. Run `git submodule update --init --recursive` from the root
  and rerun `verify_source.py`. The local compatibility package renames
  Wiener's finite-difference function to avoid a name collision with
  `grh-compact`. [Compatibility and source verification](vendor/goldbach-compat/README.md)
- The upstream `conditionalGoldbach` default target is the umbrella module
  `ConditionalGoldbach`. Its import graph at this pin includes the five
  `Proofs.*` modules directly imported by Paper. It covers the modules
  reachable from that umbrella. Lake follows Paper's own imports when run
  from `lean/paper`. A direct invocation through `lake env lean` expects
  the imported artifacts to exist. If it reports a missing proof `.olean`,
  first run the full Paper build or build the five modules explicitly from
  `lean/paper` using the same dependency graph.

```sh
lake build \
  @conditionalGoldbach/+ConditionalGoldbach.Proofs.PrimePairs \
  @conditionalGoldbach/+ConditionalGoldbach.Proofs.CharacterGrowth \
  @conditionalGoldbach/+ConditionalGoldbach.Proofs.CharacterZeroExpansion \
  @conditionalGoldbach/+ConditionalGoldbach.Proofs.GammaDifference \
  @conditionalGoldbach/+ConditionalGoldbach.Proofs.PoleLogDerivative
```

## Verified proof status

The code baseline `bbc0d1f` passed the full build (10,695 jobs), smoke checks
and `AUDIT PASSED` (1,751 reports for 1,748 declarations, zero unexpected
axioms).

| Area | Status |
|---|---|
| Appendix K and Theorems 3.1–3.3 | The six K integrability conditions hold for independent L² inputs. The K block and full residual quadratic form vanish on the closed band through `exp Ξ ≤ N/2`, including equality. K3 has unconditional C¹ regularity at the origin, with higher regularity characterized by a weighted moment. [K block status](../../docs/K-BLOCK-STATUS.md) |
| Lemma 3.4 and Sections 4–6 | The zero expansion counts multiplicities and has a two-sided integer enumeration. The HS/Poisson factorization, Hardy weight, Dirichlet Green variational identity and matrix-element formulas have Lean proofs for the stated domains. [Proof details](../../docs/REMAINING.md) |
| Hexagon and (R) | The original density theorem is formalized on the original operator. Three fixed witnesses and a separate audited argument giving arbitrarily large even counterexamples refute (R). [Hexagon](src/HexagonRealBlocks.lean) · [Asymptotic refutation](src/LiLiuSpectral.lean) |
| Section 7 | The three strict counterexamples, threshold intervals, full arithmetic contributions and first lower-window segment energy bounds are kernel-checked. The narrower published intervals for the normalized quotient still need full segment-by-segment Lean verification. [Certificate status](../../docs/REMAINING.md#第-7-节可复核的阈值与积分范围) |
| Li–Liu main theorem | The pinned GRH theorem supplies the Dirichlet premise. The original asymptotic and eventual Goldbach conclusion still depend on the existence of a width satisfying (S), which remains open. [Main theorem](src/LiLiuMain.lean) · [One-sided frequency criterion](src/LiLiuOneSided.lean) |

For task handoff, see the [K1–K15 checklist](../../docs/formalization/APPK-CLOUD-HANDOFF.md)
and the [remaining work](../../docs/REMAINING.md).
