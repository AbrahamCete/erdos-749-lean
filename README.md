# Erdős problem 749: kernel-checked partial theorems

**The constant-cap problem remains open.** See the
[Wave 4 synthesis](../../problems/erdos-749/wave4/RESULTS.md),
[Wave 3 synthesis](../../problems/erdos-749/wave3/RESULTS.md),
[Wave 2 synthesis](../../problems/erdos-749/wave2/RESULTS.md),
[detailed results](../../problems/erdos-749/WAVE2_RESULTS.md) and
[Wave 1 report](../../problems/erdos-749/RESULTS.md).
[`Setup.lean`](Erdos749/Setup.lean) reproduces the density
and ordered-convolution definitions from Formal Conjectures.
`Erdos749.erdos_749 : Prop` is the open proposition, not a proof.
[`CheckAxioms.lean`](CheckAxioms.lean) checks its right-hand side by
definitional equality against the stated target.

## Wave 4 entry points

Let $M_A(j)=\max_{2^j\le t<2^{j+1}}r_A(t)$, counting ordered
representations. [Wave 4](Erdos749/Wave4.lean) gives two different
infinite sets. Inlet has a pointwise power saving but its sumset has
lower density zero. Basin's sumset has ordinary density one but its
power saving allows rare exceptional shells.

| Result | Lean entry points (omit `Erdos749.`) |
|---|---|
| An infinite chain of near-complete cyclic panels with controlled consecutive switches | [`Reed.Power.rolling`](Erdos749/ReedRolling.lean) |
| One finite set covering almost all of every band from $N$ through at least $N^{1+1/208}$, with all-target peak $\le(\log_2 N)^{2003/2004}$ | [`Sound.arcs`](Erdos749/SoundArc.lean) |
| One infinite set with eventual prefix maximum $\le(\log_2 N)^{4007/4008}$, upper sumset density one and lower density zero | [`Inlet.runs`](Erdos749/InletCrest.lean) |
| One infinite set with ordinary sumset density one, missed fraction $O((\log N)^{-1/1002})$, and $M_A(j)^{4008}\le j^{4007}$ except for $O(L^{1/1002})$ whole shells $j<L$ | [`Basin.basin`](Erdos749/BasinPinnacle.lean) |
| Same construction, no shells omitted: $\sum_{j<L} M_A(j)^p\le 2^{1048}L^{p+1/1002}$ for all sufficiently large $L$ and all integers $p\ge4004$ | [`Basin.moments`](Erdos749/BasinMoment.lean) |

The power-mean saving tends to zero as $p$ grows. Basin's uniform
prefix maximum is only $O(\log N/\log\log N)$; for that statistic
alone Wave 3's `Narrows` is stronger. See the [Wave 4 synthesis](../../problems/erdos-749/wave4/RESULTS.md)
for the distinction between ordinary density and control at every target.

## Wave 3 entry points

Write $r_A(t)$ for ordered representations and $A(N)=\#(A\cap[0,N))$.
Names omit `Erdos749.`. The [Wave 3 synthesis](../../problems/erdos-749/wave3/RESULTS.md)
links all 27 proof notes.

| Result | Lean entry points |
|---|---|
| One complete basis, $\max_{t\le N}r_A(t)=O(\log N/(\log\log N)^2)$, saving both triple-log factors from Keel | [`Narrows.prefixes`, `complete`, `table`](Erdos749/NarrowsComplete.lean) |
| Nested subsets of one such basis, size $\le Hk\sqrt N$, lower sumset density $\ge1-2e^{-k^2}$; density one under any divergent size budget | [`Estuary.nested`](Erdos749/EstuaryShared.lean), [`fixed`](Erdos749/EstuaryBudget.lean), [`coupling`](Erdos749/EstuaryCoupling.lean) |
| For every sufficiently large fixed $g$, global cap $2g$ and eventual $A(N)\ge N^{1/2-\delta(g)}$ with $\delta(g)=\exp(-(\log g/(2^{30}\log\log g))^2)$ | [`Ash.improved`](Erdos749/AshRate.lean), [`Spruce.improved`](Erdos749/SprucePlan.lean) |
| Peak below every fixed positive power of $\log N$ eventually, logarithmic sumset density one | [`Fjord.exceptional`](Erdos749/FjordSummable.lean) |
| Arbitrarily slow diverging representation bounds with upper density one and lower density zero; exact lower-density criteria | [`Grove.slow`](Erdos749/GroveSlow.lean), [`slow_iff`, `cofinal_iff`](Erdos749/GroveRate.lean), [`tolerance_iff`](Erdos749/GroveTolerance.lean) |
| Recurrent differences in self-supporting networks; conditional $18/19$ ceiling at cap eight under nineteen economical cuts | [`Glacier.abundant`](Erdos749/GlacierAlpine.lean), [`Scree.nineteen`](Erdos749/ScreeCrest.lean), [`Spur.eight_debt`](Erdos749/SpurPressure.lean) |
| Sufficient Fourier condition on a regular fixed-cap set, and necessary escape of energy under a disproof | [`Tide.white`, `tempest`](Erdos749/TideCrest.lean), [`probe_iff`](Erdos749/TideProbe.lean) |
| Every prescribed $S(N)=O(N^\alpha)$, $0\le\alpha<1/2$, can be covered at constant cap with sumset density zero | [`Hearth.subroot`, `cover`](Erdos749/HearthCinder.lean), [`lists`](Erdos749/HearthPower.lean) |

The complete-basis rate still diverges. The fixed-cap power loss is
positive for every fixed $g$. Neither the stronger thin-set estimates
nor the conditional obstructions settle the constant-cap question.

## Wave 2 entry points

Names below omit the prefix `Erdos749.`. Representations are ordered;
$A(N)$ counts elements strictly below $N$.

| Result | Main declarations |
|---|---|
| One basis $A+A=\mathbb N$, prefix maximum $O(\log N\,(\log\log\log N)^2/(\log\log N)^2)$ | [`Keel.complete`, `prefixes`, `table`](Erdos749/KeelComplete.lean) |
| Same representation order, density one with any divergent size overhead on $\sqrt N$, or density $\ge1-\varepsilon$ with bounded overhead | [`Jetty.full`, `fixed`](Erdos749/JettyLimit.lean), [`Harbor.full` and `fixed` at the earlier rate](Erdos749/HarborQuotaLimit.lean) |
| Cyclic layers with simultaneous mixed-count bounds; complete front layers | [`Trellis.supply`](Erdos749/TrellisSupply.lean), [`Trident.supply`, `flexible`](Erdos749/TridentSupply.lean) |
| Global cap four, $A(N)\ge N^\alpha$ eventually for any chosen $\alpha<0.46028937$ | [`Glide.power_growth`](Erdos749/GlideRun.lean) |
| Fixed ordered cap $2g$: exponent deficits of order $1/(g\log g)$, then $1/g^2$, then smaller than every inverse power for large $g$ | [`Pulse.logarithmic`](Erdos749/PulseLog.lean), [`Trio.logarithmic`](Erdos749/TrioLog.lean), [`Orchard.quadratic_deficit`](Erdos749/OrchardRate.lean), [`Canopy.superpolynomial`, `logarithmic`](Erdos749/CanopyRate.lean) |
| Finite tests through $N=262144$: growth score 1 at cap four, no missing sums below $N$ at cap 20 | [`Packed.all_scales`](Erdos749/PackedBeam.lean), [`Wide.full_20_262144`](Erdos749/WideAt20.lean), [`Wide.table`](Erdos749/WideTable.lean) |
| Angular certificate barrier at cap nine and exact separate-target moment thresholds | [`Angular.Dual.no_nine`](Erdos749/DualBound.lean), [`Moment.Prism.criterion`](Erdos749/PrismCriterion.lean) |
| Degree-six squares and cap/coverage localizers at cap eight; signed, not a probability | [`Moment.Sextet.growing`](Erdos749/SextetGrowing.lean), [`Moment.Zenith.growing`](Erdos749/ZenithLimit.lean), [`Moment.Crown.growing`](Erdos749/CrownLimit.lean), [`Moment.Vela.growing_no_tail`](Erdos749/VelaLimit.lean) |
| Complete anchored proof hierarchy, with degree lower bound | [`Moment.Apex.negation_iff`, `Proof.lower_bound`](Erdos749/ApexComplete.lean) |

The distinction is the quantifier in [`FiniteTest.finite_iff`](Erdos749/FiniteTable.lean):
the cap may depend on the desired precision, **not** on the horizon.
The basis bound still grows; the constant-cap exponents are below
$1/2$. Dual barriers limit particular proof systems, not all arguments.

## Reproduce from a clean checkout

Use the release cache. Keep the pinned dependency tree: do not update
Mathlib to a moving branch or rebuild it from source.

```bash
cd lean/erdos-749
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

## Wave 4 verification transcript — 22 December 2026 UTC

The 1,708 prior proof files and the pinned dependency files match
`50b37df`. The root retains every old line and adds only
`import Erdos749.Wave4`. Its transitive imports cover all 186 new
modules (57 Reed, 77 Sound, 31 Inlet, 20 Basin and the Wave 4 entry
point), adding 3,386 declarations. The build used the pinned cache.

All three commands exited 0 without warnings. The fresh replay checks
the entire root, including Wave 4. A successful replay prints nothing.

| Command | Observed result | Complete stdout and stderr |
|---|---|---|
| `lake build` | `Build completed successfully (5504 jobs).` | [286 bytes](verification/wave4/build.txt) |
| `lake env lean CheckAxioms.lean` | `Axiom whitelist passed: 32611 declarations in 1895 project modules.` | [393,160 bytes](verification/wave4/axioms.txt) |
| `lake env leanchecker --fresh Erdos749` | Exit 0, no output | [0 bytes](verification/wave4/leanchecker.txt) |

The nine new signature and dependency reports use only
`[propext, Classical.choice, Quot.sound]`. The final whitelist audit
checks all declarations by module, including private auxiliaries.
No `sorry`, `admit` or `native_decide` occurs in the project Lean sources.

## Wave 3 verification transcript — 21 December 2026 UTC

The dependency pins above and all 1,148 Wave 1–2 library source files
match `539d374`. The old root imports remain verbatim; 27 new imports
bring the full transitive closure to **1,709 project modules**, including
the root. Wave 3 adds **560 modules and 9,018 declarations**.
All three commands exited 0 without warnings. The build reused the
pinned dependency cache; the separate kernel replay was fresh.

| Command | Observed result | Complete stdout and stderr |
|---|---|---|
| `lake build` | `Build completed successfully (5149 jobs).` | [131 bytes](verification/wave3/build.txt) |
| `lake env lean CheckAxioms.lean` | `Axiom whitelist passed: 29225 declarations in 1709 project modules.` | [390,148 bytes](verification/wave3/axioms.txt) |
| `lake env leanchecker --fresh Erdos749` | Exit 0, no output | [0 bytes](verification/wave3/leanchecker.txt) |

The audit adds 464 paired signatures and axiom reports. Of the 1,078
individual dependency reports, 1,077 use
`[propext, Classical.choice, Quot.sound]` and `Reef.PassageMenu` uses
only `[propext, Quot.sound]`. The final module-based whitelist checks
**every** declaration, including private auxiliaries. No proof placeholders
or `native_decide` occur in the project Lean sources. The replay checks
the imported proof terms, not the truth of the still-open proposition.

## Wave 2 verification transcript — 20 December 2026 UTC

All three commands ran from this directory, exited 0 and emitted no
warnings. The pinned build cache was retained; the final build used
the full library target, and the separate kernel replay was fresh.

| Command | Observed result | Complete stdout and stderr |
|---|---|---|
| `lake build` | `Build completed successfully (4577 jobs).` | [91 bytes](verification/wave2/build.txt) |
| `lake env lean CheckAxioms.lean` | `Axiom whitelist passed: 20207 declarations in 1149 project modules.` | [229,796 bytes](verification/wave2/axioms.txt) |
| `lake env leanchecker --fresh Erdos749` | Exit 0, no output | [0 bytes](verification/wave2/leanchecker.txt) |

The import closure of [`Erdos749.lean`](Erdos749.lean) includes all
1,148 library source files and the root. Wave 2 adds **826 modules
and 15,217 declarations** to the Wave 1 baseline. All 322 pre-existing
library files and the original root imports are preserved. The Wave 1
signature and dependency output is unchanged before its old summary line.

[`CheckAxioms.lean`](CheckAxioms.lean) includes 388 additional named
signatures and corresponding dependency reports. All 614 individual
reports list exactly `[propext, Classical.choice, Quot.sound]`; the
final module-based whitelist checks **every** declaration, including
private auxiliaries. The final lines were:

```text
'Erdos749.Keel.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos749.Keel.prefixes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos749.Keel.table' depends on axioms: [propext, Classical.choice, Quot.sound]
Axiom whitelist passed: 20207 declarations in 1149 project modules.
```

The [independent computational audits](../../problems/erdos-749/wave2/computation.md)
replayed 914 records, checked the exact scalar moment certificates
and regenerated seven Lean files byte for byte. The kernel does not
trust those searches, generators or external computations.

## Wave 1 verification transcript (archived)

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

## Wave 1 entry points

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

Python is not used by the proof checker. See the [Wave 2 replay and
generation instructions](../../problems/erdos-749/wave2/computation.md)
and [Wave 1 computational record](../../problems/erdos-749/RESULTS.md#3-computational-record-and-reproduction).
