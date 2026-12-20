# Erdős #749 (`32z5xb`): Claim-to-Lean Map for Items 3–5

This note maps every English claim in **Items 3, 4, and 5** of submission `32z5xb`
to its exact Lean 4 declaration, file location, and unpacked custom definitions in
[`AbrahamCete/erdos-749-lean`](https://github.com/AbrahamCete/erdos-749-lean)
(Zenodo v1.0: `https://doi.org/10.5281/zenodo.25400557`, Lean + Mathlib `v4.34.1`).

All 16 theorem names below are checked in `CheckAxioms.lean` and depend only on
`[propext, Classical.choice, Quot.sound]`.

---

## Core shared primitives (bridge to `FormalConjectures` / `Mathlib`)

All custom definitions in Items 3–5 unpack directly to `Set ℕ`, `Finset ℕ`, and
the `FormalConjectures` interfaces in `Erdos749/Setup.lean`
(`AdditiveCombinatorics.sumRep`, `Set.partialDensity`, `Set.lowerDensity`, `Set.upperDensity`):

| Symbol | File : Line | Exact Lean definition | Mathematical meaning |
|---|---|---|---|
| `box A N` | `Erdos749/Truncation.lean:11` | `(Finset.range N).filter (· ∈ A)` | Prefix $A \cap [0, N)$ as a `Finset ℕ`. |
| `window B u N` | `Erdos749/TrapWindows.lean:11` | `(Finset.Ico u (u + N)).filter (· ∈ B)` | Shifted window $B \cap [u, u+N)$. |
| `ways D S n` | `Erdos749/Ways.lean:13` | `((D ×ˢ S).filter (fun t => t.1 + t.2 = n)).card` | Ordered mixed sum count $(1_D * 1_S)(n)$ for finite sets $D, S$. |
| `support S` | `Erdos749/Ways.lean:14` | `(S ×ˢ S).image (fun t => t.1 + t.2)` | Finite self-sumset $S + S$. |
| `holes P N` | `Erdos749/Layers.lean:59` | `Finset.range N \ support P` | Missing sums in $[0, N) \setminus (P + P)$. |
| `mixed D B n` | `Erdos749/TrapMix.lean:16` | `ways (box D (n + 1)) (box B (n + 1)) n` | Ordered mixed representation count $r_{D,B}(n) = (1_D * 1_B)(n)$ for $D, B : \mathrm{Set}\;\mathbb{N}$. Note `TrapMix.self`: `mixed B B n = sumRep B n`. |
| `compatible D B k` | `Erdos749/TrapMix.lean:19` | `∀ n : ℕ, mixed D B n ≤ k` | Uniform mixed representation cap $\sup_n r_{D,B}(n) \le k$. |

---

## Item 3 — Sharp short-pair threshold for extending infinite histories

### Custom definitions (unpacked)
- `Erdos749.Trap.Partner.near D N v` (`Erdos749/PartnerPairs.lean:20`):
  `v.1 ∈ D ∧ v.2 ∈ D ∧ v.1 ≠ v.2 ∧ v.1 < v.2 + N ∧ v.2 < v.1 + N`
  (ordered distinct pairs in $D^2$ with $0 < |v_1 - v_2| < N$).
- `Erdos749.Trap.Partner.economy D p d` (`Erdos749/PartnerPairs.lean:23`):
  `∀ (N : ℕ) (P : Finset Pair), (∀ v ∈ P, near D N v) → P.card ≤ d * N^(p + 1)`
  (total short-pair volume $Q_D(N) \le d N^{p+1}$ with no endpoint cutoff).
- `Erdos749.Trap.Partner.strong B g` (`Erdos749/PartnerCount.lean:45`):
  `∃ C : ℕ, ∀ᶠ N in atTop, N^g ≤ C * (box B N).card^(2*g + 1)`
  (i.e. $|B \cap [0, N)| \gg N^{g/(2g+1)}$ eventually).
- `Erdos749.Trap.Envelope.fits D φ` (`Erdos749/EnvelopeVolume.lean:50`):
  `∀ᶠ N in atTop, ∀ P : Finset Pair, (∀ v ∈ P, Partner.near D N v) → P.card ≤ N^(φ N)`
  (i.e. $Q_D(N) \le N^{\varphi(N)}$ eventually).
- `Erdos749.Trap.Envelope.faint B` (`Erdos749/EnvelopeSmall.lean:27`):
  `∀ a : ℕ, 0 < a → ∀ᶠ N in atTop, ∀ u, (window B u N).card^a ≤ N`
  (i.e. $\sup_u |B \cap [u, u+N)| \le N^{1/a}$ eventually for every $a \ge 1$, equivalently $\le N^\eta$ for every $\eta > 0$).
- `Erdos749.Trap.Envelope.hostile D` (`Erdos749/EnvelopeThreshold.lean:16`):
  `∀ k B, compatible D B k → faint B`
  (every bounded-mixed companion $B$ of $D$ is `faint`).
- `Erdos749.Trap.Envelope.guarantee p k` (`Erdos749/EnvelopePrice.lean:58`):
  `∀ D, (∀ n, sumRep D n ≤ 4) → (∃ d, Partner.economy D p d) → ∃ B, Disjoint D B ∧ (∀ n, sumRep B n ≤ 2) ∧ compatible D B k ∧ Partner.strong B 1`.

### Claim-to-theorem map
1. **Polynomial short-pair volume gives growth $\gg N^{g/(2g+1)}$ and mixed cap $(2g+1)(2p+1)$**
   - Theorem: `Erdos749.Trap.Partner.polynomial` (`Erdos749/PartnerPositive.lean:66`)
   - Signature:
     ```lean
     theorem polynomial (hg : 0 < g) (hc : ∀ n, sumRep D n ≤ c) (hd : economy D p d) :
         ∃ B : Set ℕ, Disjoint D B ∧ (∀ n, sumRep B n ≤ 2*g) ∧
           compatible D B (2*g + (4*g + 2)*p + 1) ∧ strong B g
     ```
     (Note algebraically `2*g + (4*g + 2)*p + 1 = (2*g + 1)*(2*p + 1)`.)
   - Special cases without self cap on $D$: `Erdos749.Trap.Partner.linear` (`p = 0`, `PartnerPositive.lean:72`) and `Erdos749.Trap.Partner.below_four` (`∀ n, sumRep D n ≤ 3`, `PartnerPositive.lean:78`).
2. **Optimal mixed budget $\Theta(p+1)$ for `sumRep D ≤ 4` and Sidon ($g=1$) response**
   - Theorem: `Erdos749.Trap.Envelope.linear_budget` (`Erdos749/EnvelopePrice.lean:62`)
   - Signature:
     ```lean
     theorem linear_budget (p : ℕ) :
         guarantee p (6*p + 3) ∧ ∀ k, 4*(k + 2) ≤ p + 1 → ¬ guarantee p (k + 1)
     ```
3. **Sharp iff threshold for existence of a hostile host (`c ≥ 4` and `φ → ∞`)**
   - Theorem: `Erdos749.Trap.Envelope.threshold` (`Erdos749/EnvelopeThreshold.lean:75`)
   - Signature:
     ```lean
     theorem threshold (c : ℕ) (hm : Monotone φ) :
         (∃ D : Set ℕ, (∀ n, sumRep D n ≤ c) ∧ fits D φ ∧ hostile D) ↔
           4 ≤ c ∧ Tendsto φ atTop atTop
     ```

---

## Item 4 — Sharp fourth-root & frozen-prefix mixed minimax laws

### 4A. Fourth-root law at cap 4 (`Erdos749/FourthCost.lean`, `Erdos749/AmpPeaks.lean`)

#### Custom definitions (unpacked)
- `Erdos749.Trap.Fourth.reach d t` (`Erdos749/FourthCost.lean:15`): `(t^4)^(8 * budget d t)`, an explicit finite upper bound on the target sum `n`.
- `Erdos749.Trap.Fourth.calendar f` (`Erdos749/FourthSchedule.lean:18`): `8 ≤ f 0 ∧ ∀ i, 8 * f i ^ 2 ≤ f (i + 1)`.
- `Erdos749.Trap.Amp.inks K` (`Erdos749/AmpPalette.lean:20`): `range K ×ˢ (univ : Finset Bool)` (cardinality `2 * K`).
- `Erdos749.Trap.Amp.coloured B K` (`Erdos749/AmpPalette.lean:61`): `B` is covered by `2 * K` Sidon sets (`sumRep (C i) n ≤ 2`).
- `Erdos749.Trap.Amp.sharp_on D K g` (`Erdos749/AmpClock.lean:43`): infinitely often in `i`, every `2*K`-Sidon-coloured `B` with `(B+B).partialDensity Set.univ (g i^4) ≥ 1/2` satisfies `g i < 512*(4*K)^2 * mixed D (box B (g i^4)) n` for some `n ∈ [g i^4, reach (4*K) (g i))`.
- `Erdos749.Trap.Amp.paired D B b K f` (`Erdos749/AmpRate.lean:16`): `sumRep B ≤ 64*K+40`, `coloured B K`, `lowerDensity (B+B) = 0`, `(B+B).partialDensity Set.univ (f i^4) ≥ 1 - 1541/(K+6)` for all `i`, upper mixed bound `mixed D (box B N) n ^ 4 ≤ (2*K*(b+1))^4 * N` for all `N, n`, and matching lower bound `f i < 512*(4*K)^2 * mixed D (box B (f i^4)) n` infinitely often.

#### Claim-to-theorem map
1. **Worst-case mixed cost $\Theta(H^{1/4})$ at $H = t^4$ ($t \ge 1024 \cdot 16^2 = 262144$)**
   - Theorem: `Erdos749.Trap.Fourth.sharp` (`Erdos749/FourthCost.lean:48`)
   - Signature:
     ```lean
     theorem sharp (ht : 1024*16^2 ≤ t) :
         (∀ D : Set ℕ, (∀ n, sumRep D n ≤ 4) →
           ∃ B : Finset ℕ, B ⊆ range (t^4) ∧ t^2 ≤ 16*B.card ∧
             (∀ n, ways B B n ≤ 2) ∧ ∀ n, mixed D B n ≤ t) ∧
         (∃ G : Finset ℕ, G ⊆ range (reach 16 t) ∧ (∀ n, ways G G n ≤ 4) ∧
           ∀ B ⊆ range (t^4), t^2 ≤ 16*B.card → (∀ n, ways B B n ≤ 3) →
             ∃ n : ℕ, t^4 ≤ n ∧ n < reach 16 t ∧ t < 131072 * mixed G B n)
     ```
2. **Amplified near-full upper-density version for both players**
   - Theorem: `Erdos749.Trap.Amp.peaks` (`Erdos749/AmpPeaks.lean:27`)
   - Signature:
     ```lean
     theorem peaks {h : ℕ} (hh : 0 < h) {ε : ℝ} (he : 0 < ε) (φ : ℕ → ℕ) :
         ∃ (D B : Set ℕ) (c b K : ℕ) (g : ℕ → ℕ), Fourth.calendar g ∧
           (∀ n, sumRep D n ≤ c ∧ sumRep B n ≤ c) ∧
           (1-ε ≤ (D+D).upperDensity) ∧ (1-ε ≤ (B+B).upperDensity) ∧
           (D+D).lowerDensity = 0 ∧ (B+B).lowerDensity = 0 ∧
           (∃ᶠ X in atTop, ∀ i < h, 1-ε ≤ (D+D).partialDensity Set.univ (X*slowRatio X^i)) ∧
           (∀ i, 1-ε ≤ (B+B).partialDensity Set.univ (g i^4)) ∧
           Flag.universal D φ ∧ sharp_on D K g ∧ paired D B b K g
     ```
   (Also see `Erdos749.Trap.Fourth.frozen` in `FourthCost.lean:29` and `Erdos749.Trap.Fourth.generic_match` / `matching_pair` in `FourthMatch.lean` for the unamplified calendar version.)

---

### 4B. Frozen-prefix mixed minimax laws (`Erdos749/MixedArbitrary.lean`, `MixedUniform.lean`, `MixedThreshold.lean`)

#### Custom definitions (unpacked)
- `Erdos749.Mixed.critical P` (`Erdos749/MixedArbitrary.lean:20`): `Real.log P / Real.log (Real.log P)`.
- `Erdos749.Mixed.orderScale P L` (`Erdos749/MixedOrder.lean:15`): `Real.log (L * P) / Real.log (L * Real.log P)`.
- `Erdos749.Mixed.volume K` (`Erdos749/MixedUpper.lean:28`): `(2 * K)^2`.
- `Erdos749.Mixed.allowance K` (`Erdos749/MixedStage.lean:15`): `81920 * volume K`.
- `Erdos749.Mixed.gap K` (`Erdos749/MixedFresh.lean:18`): `4 * (2 * volume K + 1)`.
- `Erdos749.Mixed.cutoff K` (`Erdos749/MixedMinimax.lean:18`): `256 + 4*K + allowance K + (2*allowance K)^2 * (2*K)^4`.
- `Erdos749.Mixed.stage N K C D` (`Erdos749/MixedStage.lean:17`):
  `D ⊆ range N ∧ K^2 * (holes D N).card ≤ 23 * N ∧ ∀ n, ways D D n ≤ C`
  (confined to `[0, N)`, missing at most a `23 / K^2` fraction of `[0, N)` in `D + D`, and self cap `≤ C`).
- `Erdos749.Mixed.continuation D P L K C H` (`Erdos749/MixedFresh.lean:20`):
  `∃ G, stage ((L*P)^2) K C G ∧ G ∩ range (P^2) = D ∧ ∀ n, ways D (G \ D) n ≤ H`
  (extends frozen `D` to a stage `G` on `[0, (LP)^2)` with same self cap `C` and mixed cost `≤ H` on genuinely new elements `G \ D`).
- `Erdos749.Mixed.forced D P L K C k` (`Erdos749/MixedFresh.lean:24`):
  `∀ G, stage ((L*P)^2) K C G → ∃ n, k ≤ ways D (G \ D) n`
  (lower bound holds even without requiring `G ∩ range (P^2) = D`).

#### Claim-to-theorem map
1. **Arbitrary-old-set lower bound $\Omega(\log P / \log\log P)$**
   - Theorems: `Erdos749.Mixed.arbitrary_old` (`MixedArbitrary.lean:77`) and `Erdos749.Mixed.arbitrary_interval` (`MixedArbitrary.lean:116`)
   - Signature (`arbitrary_old`):
     ```lean
     theorem arbitrary_old (hc : 0 < C) :
         ∀ᶠ P : ℕ in atTop, ∃ D ⊆ range (P^2),
           D.card ≤ P ∧ (D.card:ℝ)*(critical P)^2 ≤ 65536*P ∧
           (∀ n, (ways D D n:ℝ) ≤ 36*critical P) ∧
           ∀ F ⊆ range (C*P^2), P ≤ C*F.card → (∀ n, (ways F F n)^32 ≤ P) →
             ∃ n, critical P ≤ 128*ways D F n
     ```
2. **Matching $\Theta_K(\log(LP) / \log(L \log P))$ minimax for universal extension of near-full frozen stages**
   - Theorem: `Erdos749.Mixed.sharp_fresh` (`Erdos749/MixedUniform.lean:53`)
   - Signature:
     ```lean
     theorem sharp_fresh (hK : 8 ≤ K) :
         ∀ᶠ P : ℕ in atTop, ∀ L, gap K ≤ L → ∃ k : ℕ,
           (k:ℝ) ≤ cutoff K * orderScale P L ∧ orderScale P L ≤ 68*k ∧
           (∀ D, stage (P^2) K (allowance K*k) D →
             continuation D P L K (allowance K*k) (4096*volume K*k)) ∧
           (∃ D, stage (P^2) K (allowance K*k) D ∧
             ∀ G, stage ((L*P)^2) K (allowance K*k) G →
               ∃ n, k ≤ cutoff K * ways D (G \ D) n)
     ```
3. **Explicit power-gap family $N^{20k} = M^{20k+1}$ with linear-in-$k$ minimax cost**
   - Theorem: `Erdos749.Mixed.power_fresh` (`Erdos749/MixedThreshold.lean:28`)
   - Signature:
     ```lean
     theorem power_fresh (hK : 8 ≤ K) (hk : cutoff K ≤ k) (hu : 4*k ≤ u) :
         let P := u^(40*k); let M := P^2; let N := (u^2*P)^2
         N^(20*k) = M^(20*k+1) ∧
         (∀ D, stage M K (allowance K*k) D →
           continuation D P (u^2) K (allowance K*k) (4096*volume K*k)) ∧
         (∃ D, stage M K (allowance K*k) D ∧
           ∀ L, gap K ≤ L → L ≤ u^2 → forced D P L K ((k*u)^(2*k)) k) ∧
         gap K ≤ u^2 ∧ allowance K*k ≤ (k*u)^(2*k)
     ```

---

## Item 5 — Multiscale peak constructions (`Erdos749/Clusters.lean`, `Erdos749/Peaks.lean`)

These statements use **only** `FormalConjectures` / `Mathlib` primitives (`sumRep`, `partialDensity`, `upperDensity`, `lowerDensity`, `Finset.range`, `holes`, `ways`) plus the single helper `slowRatio n := ⌊Real.log (Real.log n)⌋₊` (`Erdos749/Clusters.lean:17`).

1. **Infinite multiscale $\lfloor \log\log X \rfloor$-ratio construction (linear-in-$h$ cap, relaxation of Tao comment #5274)**
   - Theorem: `Erdos749.Packets.Clusters.infinite_loglog` (`Erdos749/Clusters.lean:66`)
   - Signature:
     ```lean
     theorem infinite_loglog (hh : 0 < h) {ε : ℝ} (he : 0 < ε) :
         ∃ A : Set ℕ, (∀ n, sumRep A n ≤ 144*(64*⌈372/ε⌉₊ + 20)*(2*h + 4) + 48) ∧
           (A + A).lowerDensity = 0 ∧
           ∃ᶠ X in atTop, ∀ i < h, 1 - ε ≤ (A + A).partialDensity Set.univ (X * slowRatio X ^ i)
     ```
   - Finite nested-prefix companion: `Erdos749.Packets.Clusters.finite_loglog` (`Erdos749/Clusters.lean:56`):
     ```lean
     theorem finite_loglog (hh : 0 < h) (K : ℕ) :
         ∀ᶠ X in atTop, ∃ P : ℕ → Finset ℕ, Monotone P ∧
           (∀ i, P i ⊆ range (X * slowRatio X ^ i)) ∧
           (∀ i < h, (K + 6) * (holes (P i) (X * slowRatio X ^ i)).card ≤ 372 * (X * slowRatio X ^ i)) ∧
           (∀ i j n, ways (P i) (P j) n ≤ 144*(64*K + 20)*(2*h + 4) + 48)
     ```
2. **Infinite power-gap peak sequence $M_{j+1}^h \le M_j^{h+1}$**
   - Theorem: `Erdos749.Packets.power_gap_witness` (`Erdos749/Peaks.lean:45`)
   - Signature:
     ```lean
     theorem power_gap_witness (hh : 0 < h) {ε : ℝ} (he : 0 < ε) :
         ∃ (A : Set ℕ) (M : ℕ → ℕ), StrictMono M ∧
           (∀ j, M (j + 1)^h ≤ M j^(h + 1)) ∧
           (∀ j, 1 - ε ≤ (A + A).partialDensity Set.univ (M j)) ∧
           (∀ n, sumRep A n ≤ (64*⌈23/ε⌉₊ + 20)*(2*h + 6)) ∧
           1 - ε ≤ (A + A).upperDensity ∧ (A + A).lowerDensity = 0
     ```
   (Explicit rational-error form: `Erdos749.Packets.recurrent_peaks`, `Erdos749/Peaks.lean:30`.)
