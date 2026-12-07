# Lean formalization

The Lean project in [paper/](paper/README.md) formalizes the Li–Liu residual
operator, Hexagon's refutation of (R), and the structural results of the
companion note.

Use the [pinned dependencies and fresh-checkout instructions](paper/README.md#build-from-a-fresh-checkout)
to prepare a machine. The project uses Lean 4.35.0 and a separate
`lean/grh-lean` checkout alongside the tracked Goldbach support submodule.

From the repository root, after setup, run:

```sh
(cd lean/paper && lake build)
python3 lean/audit_all.py
```

The audit scans the project sources for forbidden constructs and checks the
reported theorem and lemma dependencies against `propext`, `Classical.choice`
and `Quot.sound`. See the [current proof status](paper/README.md#verified-proof-status)
and the [remaining work](../docs/REMAINING.md) for the exact scope of the
proved results and the open condition (S).
