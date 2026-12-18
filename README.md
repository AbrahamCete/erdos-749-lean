# Erdős problem 749: kernel-checked partial theorems

**No proof or refutation of #749 is claimed.** [The report](docs/RESULTS.md)
states the theorems, hypotheses, source comparisons and exact remaining
barrier. [`Setup.lean`](Erdos749/Setup.lean) reproduces the density
and ordered-convolution definitions from Formal Conjectures.
`Erdos749.erdos_749 : Prop` is the open proposition, not a proof.
[`CheckAxioms.lean`](CheckAxioms.lean) checks its right-hand side by
definitional equality against the stated target.

## Reproduce from a clean checkout

Use the release cache. Keep the pinned dependency tree: do not update
Mathlib to a moving branch or rebuild it from source.

```bash
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake env leanchecker --fresh Erdos749
```

* [Toolchain](lean-toolchain): `leanprover/lean4:v4.34.1`.
* [Mathlib](lakefile.toml): `v4.34.1`, [locked](lake-manifest.json)
  to `d13f23b723b8a846827a245b89c10fc7d3f11612`.
* `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`
* `Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)`

## Verification transcript

The package build directory was absent at the start; cached dependencies
in `.lake/packages` remained in place. All commands below returned exit
status 0. No warnings were emitted.

**`lake build`** — [complete output](verification/build.txt); final build
(including `EnvelopePrice.lean` and `Partner.family`): `Build completed successfully (3246 jobs).`

**`lake env lean CheckAxioms.lean`** — [complete output](verification/axioms.txt);
final lines:

```text
'Erdos749.Trap.Partner.family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos749.Trap.Partner.family_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
Axiom whitelist passed: 4990 declarations in 323 project modules.
```

Beyond the displayed signatures and individual axiom reports, the last
command in [the checker](CheckAxioms.lean) enumerates project modules
by module name, including private auxiliaries. It collects the transitive
axiom dependencies of each declaration and rejects anything outside
`[propext, Classical.choice, Quot.sound]`, or an empty project.

**`lake env leanchecker --fresh Erdos749`** — no stdout or stderr
(0 bytes), exit status 0. This separate process replays the library
root [`Erdos749.lean`](Erdos749.lean). It does not check historical
priority or the informal literature review.

## Where to start

| Topic | Main declarations / files |
|---|---|
| Polynomial and superpolynomial short-pair volume | [`PartnerPositive`](Erdos749/PartnerPositive.lean), [`EnvelopeThreshold`](Erdos749/EnvelopeThreshold.lean) |
| Fixed-cap fourth-root minimax | [`FourthCost`](Erdos749/FourthCost.lean), [`FourthMatch`](Erdos749/FourthMatch.lean), [`AmpPeaks`](Erdos749/AmpPeaks.lean) |
| Near-full frozen-prefix minimax | [`MixedUniform`](Erdos749/MixedUniform.lean), [`MixedArbitrary`](Erdos749/MixedArbitrary.lean) |
| Cap-four obstructions | [`TrapWordCap`](Erdos749/TrapWordCap.lean), [`TrapReach`](Erdos749/TrapReach.lean), [`FlagCombined`](Erdos749/FlagCombined.lean) |
| Density and high multiplicities | [`UpperGap`](Erdos749/UpperGap.lean), [`PositiveTail`](Erdos749/PositiveTail.lean), [`Angular`](Erdos749/Angular.lean), [`Abel`](Erdos749/Abel.lean) |
| Multiscale peaks | [`Clusters`](Erdos749/Clusters.lean), [`Peaks`](Erdos749/Peaks.lean) |
| Finite and topological equivalences | [`FiniteGuards`](Erdos749/FiniteGuards.lean), [`TrapDichotomy`](Erdos749/TrapDichotomy.lean), [`Threshold`](Erdos749/Threshold.lean) |
| Logarithmic sparsity of Sidon product codes | [`LabelDensity`](Erdos749/LabelDensity.lean), [`LabelPruning`](Erdos749/LabelPruning.lean) |

Python is not used by the proof checker. The separate probes and
certificate regeneration instructions are in [the computational
record](docs/RESULTS.md#3-computational-record-and-reproduction).
