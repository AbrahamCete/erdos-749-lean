# Erdős #749 (v2.0): Claim-to-Lean Map (Wave 1 + Wave 2)

This note maps every English claim in our **Erdős #749** public releases (Wave 1 submission `32z5xb` and Wave 2 v2.0) to its exact Lean 4 declaration, source file, verified line number, verbatim type signature, and unpacked custom definitions in [`AbrahamCete/erdos-749-lean`](https://github.com/AbrahamCete/erdos-749-lean) (Lean + Mathlib `v4.34.1`, **1,149 project modules, 20,207 declarations**, `lake build` 4,577 jobs / 0 warnings, `lake env leanchecker --fresh Erdos749` exit 0, axiom union strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`).

**No proof or refutation of constant-cap Erdős #749 (`Erdos749.erdos_749`) is claimed.**

---

## Core shared primitives (bridge to `FormalConjectures` / `Mathlib`)

All custom definitions unpack directly to `Set ℕ`, `Finset ℕ`, and the verbatim `FormalConjectures` interfaces in `Erdos749/Setup.lean` (`AdditiveCombinatorics.sumRep`, `Set.partialDensity`, `Set.lowerDensity`, `Set.upperDensity`, `Erdos749.erdos_749`):

| Symbol | File : Line | Exact Lean definition | Mathematical meaning |
|---|---|---|---|
| `box A N` | `Erdos749/Truncation.lean:11` | `(Finset.range N).filter (· ∈ A)` | Prefix $A \cap [0, N)$ as a `Finset ℕ`. |
| `preCount A N` | `Erdos749/Truncation.lean:14` | `(box A N).card` (as `ℝ`) | Prefix counting function $A(N) = \#(A \cap [0, N))$. |
| `window B u N` | `Erdos749/TrapWindows.lean:11` | `(Finset.Ico u (u + N)).filter (· ∈ B)` | Shifted window $B \cap [u, u+N)$. |
| `ways D S n` | `Erdos749/Ways.lean:13` | `((D ×ˢ S).filter (fun t => t.1 + t.2 = n)).card` | Ordered mixed sum count $(1_D * 1_S)(n)$ for finite sets. |
| `support S` | `Erdos749/Ways.lean:14` | `(S ×ˢ S).image (fun t => t.1 + t.2)` | Finite self-sumset $S + S$. |
| `holes P N` | `Erdos749/Layers.lean:59` | `Finset.range N \ support P` | Missing sums in $[0, N) \setminus (P + P)$. |
| `mixed D B n` | `Erdos749/TrapMix.lean:16` | `ways (box D (n + 1)) (box B (n + 1)) n` | Ordered mixed representation count $r_{D,B}(n) = (1_D * 1_B)(n)$; `TrapMix.self` gives `mixed B B n = sumRep B n`. |
| `compatible D B k` | `Erdos749/TrapMix.lean:19` | `∀ n : ℕ, mixed D B n ≤ k` | Uniform mixed representation cap $\sup_n r_{D,B}(n) \le k$. |
| `Harbor.refined x` | `Erdos749/HarborLogWindow.lean:45` | `x * (Real.log (Real.log x))^2 / (Real.log x)^2` | Rate function $R(e^x) = x(\log\log x)^2/(\log x)^2$, so `refined (Real.log t) = log t * (log log log t)^2 / (log log t)^2`. |
| `Harbor.Pace A rate` | `Erdos749/HarborLogWindow.lean:77` | `∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, (sumRep A t : ℝ) ≤ K * rate (Real.log t)` | Eventual pointwise representation ceiling $r_A(t) \ll \mathrm{rate}(\log t)$. |
| `FiniteTest.test k C N` | `Erdos749/FiniteTable.lean:16` | `∃ F ∈ (range N).powerset, ∀ n ∈ range N, ways F F n ≤ C ∧ k*(holes F (n+1)).card ≤ n+1` | Anchored finite prefix test $T(k, C, N)$: cap $\le C$ on $[0,N)$ and at most $(n+1)/k$ holes below every $n+1 \le N$. (`k = 0` means zero holes.) |
| `Wide.Row C N k` | `Erdos749/WideTable.lean:16` | `∀ {M D l : ℕ}, M ≤ N → C ≤ D → (k = 0 ∨ l ≤ k) → FiniteTest.test l D M` | Monotone table entry certified for all smaller horizons $M \le N$, larger caps $D \ge C$, and precisions $l \le k$ (or all $l$ when $k = 0$). |

---

## Part A — Wave 2 Headline Theorems (New in v2.0)

All declarations below appear in `CheckAxioms.lean` and pass with `[propext, Classical.choice, Quot.sound]` only.

### A1. Complete additive basis and lower-density sets with $R(N) = \frac{\log N\,(\log\log\log N)^2}{(\log\log N)^2}$
1. **Complete basis covering every natural number ($A + A = \mathbb{N}$) with prefix-maximum bound**
   - `Erdos749.Keel.complete` (`Erdos749/KeelComplete.lean:41`):
     ```lean
     theorem complete :
         ∃ A : Set ℕ, (∀ t : ℕ, t ∈ A + A) ∧ Pace A refined
     ```
   - `Erdos749.Keel.prefixes` (`Erdos749/KeelComplete.lean:77`):
     ```lean
     theorem prefixes :
         ∃ (A : Set ℕ) (K : ℝ), 0 < K ∧ (∀ t : ℕ, t ∈ A + A) ∧
           ∀ᶠ N : ℕ in atTop, ∀ t ≤ N, (sumRep A t:ℝ) ≤ K * refined (log N)
     ```
   - `Erdos749.Keel.table` (`Erdos749/KeelComplete.lean:105`):
     ```lean
     theorem table :
         ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
           FiniteTest.test k ⌈K * refined (log N)⌉₊ N
     ```
   - **Scope caveat**: No thinness bound $A(N) = O(\sqrt{N})$ is claimed for `Keel.complete`/`prefixes`; the representation ceiling still grows with $N$.
2. **Lower density $1$ (arbitrary divergent overhead over $\sqrt{N}$) and thin near-full lower density $1 - \varepsilon$ with the same $R(t)$ rate**
   - `Erdos749.Jetty.full` (`Erdos749/JettyLimit.lean:15`):
     ```lean
     theorem full {G : ℕ → ℕ} (h : Tendsto G atTop atTop) :
         ∃ A : Set ℕ, 1 ≤ (A+A).lowerDensity ∧ Pace A refined ∧
           ∀ x : ℕ, 0 < x → preCount A x ≤ G x*√(x : ℝ)
     ```
   - `Erdos749.Jetty.fixed` (`Erdos749/JettyLimit.lean:47`):
     ```lean
     theorem fixed {ε : ℝ} (hε : 0 < ε) :
         ∃ (A : Set ℕ) (D : ℝ), 0 < D ∧ 1-ε ≤ (A+A).lowerDensity ∧ Pace A refined ∧
           ∀ x : ℕ, 0 < x → preCount A x ≤ D*√(x : ℝ)
     ```

### A2. Fixed-cap infinite sets ($B_2[g]$ growth exponents)
1. **Ordered cap $4$ ($B_2[2]$) growth exponent up to $0.46028937$**
   - `Erdos749.Glide.power_growth` (`Erdos749/GlideRun.lean:102`):
     ```lean
     theorem power_growth {α : ℝ} (hα : α < 46028937/100000000) :
         ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 4) ∧
           ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ)
     ```
2. **Superpolynomially small exponent deficit $1/2 - g^{-r}$ at fixed ordered cap $2g$**
   - `Erdos749.Canopy.superpolynomial` (`Erdos749/CanopyRate.lean:75`):
     ```lean
     theorem superpolynomial (r : ℕ) (hr : 0 < r) :
         ∀ᶠ g : ℕ in atTop, ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
           ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2 - 1/(g:ℝ)^r) ≤
             ((Erdos749.box A N).card : ℝ)
     ```
   - **Scope caveat**: At fixed $g$, these lower bounds still lose a power of $N$ relative to $\sqrt{N}$ and do not give positive lower density for $A + A$.

### A3. Exact finite characterization, finite zero-hole coverage, and barriers to negative methods
1. **Exact finite reduction of `erdos_749`**:
   - `Erdos749.FiniteTest.finite_iff` (`Erdos749/FiniteTable.lean:53`):
     `theorem finite_iff : erdos_749 ↔ ∀ k > 0, ∃ C, ∀ N, test k C N`
2. **Certified finite prefix table through $N = 262{,}144$ (including zero-hole coverage at cap $20$)**:
   - `Erdos749.Wide.table` (`Erdos749/WideTable.lean:28`): certifies all rows in `problems/erdos-749/wave2/RESULTS.md` (`Row 4 256 4`, …, `Row 20 262144 0`).
   - `Erdos749.Packed.all_scales` (`Erdos749/PackedBeam.lean:65`): `Fast C N` for all `N ≤ 262144`, `4 ≤ C`.
3. **Barriers to specific negative-proof classes (scoped to their respective models)**:
   - `Erdos749.Angular.Dual.no_nine` (`Erdos749/DualBound.lean:116`): rules out a ceiling `< 1` at cap $9$ (`4 ≤ g`) across the entire Wave 1 angular certificate class (not unrestricted Fourier methods).
   - `Erdos749.Moment.Prism.criterion` (`Erdos749/PrismCriterion.lean:71`): exact threshold (`Cheap d c ↔ feasible k g`) in the separate-target, product-marginal model.
   - `Erdos749.Moment.Vela.growing_no_tail` (`Erdos749/VelaLimit.lean:44`): rules out a positive gap (`¬ Tail s d J₀ L η`) in the cap-8 order-6 signed-square / degree-5 localizer class.
   - `Erdos749.Moment.Apex.negation_iff` (`Erdos749/ApexComplete.lean:66`): `¬ erdos_749 ↔ ∃ k > 0, ∀ C, ∃ n d s, Nonempty (Proof false k C n d s)` (paired with `Erdos749.Moment.Apex.Proof.lower_bound` showing no fixed degree works for unbounded caps).

---

## Part B — Wave 1 Claim-to-Lean Map (Items 3–5 of `32z5xb`, line number corrected)

*(All 323 Wave 1 modules are preserved verbatim in v2.0. The line number of `Erdos749.Mixed.arbitrary_old` is corrected below to `MixedArbitrary.lean:62`.)*

### Item 3 — Sharp short-pair threshold for extending infinite histories
- Helpers: `Partner.near` (`PartnerPairs.lean:20`), `Partner.economy` (`PartnerPairs.lean:23`), `Partner.strong` (`PartnerCount.lean:45`), `Envelope.fits` (`EnvelopeVolume.lean:50`), `Envelope.faint` (`EnvelopeSmall.lean:27`, bounding every shifted window), `Envelope.hostile` (`EnvelopeThreshold.lean:16`), `Envelope.guarantee` (`EnvelopePrice.lean:58`).
- `Erdos749.Trap.Partner.polynomial` (`Erdos749/PartnerPositive.lean:66`), `linear` (`:72`), `below_four` (`:78`).
- `Erdos749.Trap.Envelope.linear_budget` (`Erdos749/EnvelopePrice.lean:62`): $\Theta(p+1)$ optimality for Sidon ($g = 1$) responses against cap-4 hosts.
- `Erdos749.Trap.Envelope.threshold` (`Erdos749/EnvelopeThreshold.lean:75`): iff characterization (`4 ≤ c ∧ Tendsto φ atTop atTop`) for monotone `φ`, with the stronger shifted-window conclusion `faint B`.

### Item 4 — Sharp fourth-root & frozen-prefix mixed minimax laws
- `Erdos749.Trap.Fourth.sharp` (`Erdos749/FourthCost.lean:48`): $\Theta(H^{1/4})$ minimax at $H = t^4$ ($t \ge 1024 \cdot 16^2$) for responses with $|B| \ge H^{1/2}/16$ (lower bound against a finite host `G ⊆ range (reach 16 t)`).
- `Erdos749.Trap.Amp.peaks` (`Erdos749/AmpPeaks.lean:27`): amplified near-full upper-density version using `2 * K` Sidon colours (`Amp.coloured`, `AmpPalette.lean:61`).
- `Erdos749.Mixed.arbitrary_old` (`Erdos749/MixedArbitrary.lean:62`) & `arbitrary_interval` (`Erdos749/MixedArbitrary.lean:116`): asymptotic arbitrary-old-set lower bound with old-set cap $\le 36 \log P / \log\log P$.
- `Erdos749.Mixed.sharp_fresh` (`Erdos749/MixedUniform.lean:53`) & `power_fresh` (`Erdos749/MixedThreshold.lean:28`): asymptotic frozen-stage minimax with stage cap `allowance K * k` and hole tolerance `≤ 23 / K^2` (`K ≥ 8`).

### Item 5 — Multiscale peak constructions
- `Erdos749.Packets.Clusters.finite_loglog` (`Erdos749/Clusters.lean:56`) & `infinite_loglog` (`Erdos749/Clusters.lean:66`) with `slowRatio n := ⌊Real.log (Real.log n)⌋₊` (`Clusters.lean:17`).
- `Erdos749.Packets.recurrent_peaks` (`Erdos749/Peaks.lean:30`) & `power_gap_witness` (`Erdos749/Peaks.lean:45`).
