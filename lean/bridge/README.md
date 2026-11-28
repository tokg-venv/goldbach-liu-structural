# Bridge: discharging the GRH hypothesis

The conditional theorems of `../paper/src` all take a hypothesis of the form
`GRHMod N`.  `grh-lean` (in `../grh-lean`) proves
`LFunction_eq_zero_re : DirichletLZerosOnLine`, and `DirichletLZerosOnLine`
is exactly the global form of `GRHMod`: the two differ only by the `forall N`
binder.

`GRHDischarge.lean` contains the two-line bridge.  It is kept outside the
paper project because it cannot compile until `grh-lean` has finished
building (803 source files).

Once the build completes:

1. add `require` / a path dependency on `grh-lean/grh` to
   `../paper/lakefile.toml`;
2. add `import Main` to the modules that need `GRHMod`, or move
   `GRHDischarge.lean` into `../paper/src`;
3. `lake build`.

The conditional theorems then lose their `GRHMod` argument and become
unconditional in the sense that their only remaining hypotheses are the
Li--Liu black boxes (`PNQuadFormIdentity`, `KNVanishes`, `HKernelBound`),
each of which is a named, paper-referenced assumption.
