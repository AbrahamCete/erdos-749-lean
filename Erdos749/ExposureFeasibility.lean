import Erdos749.ExposureInterior

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! The density relaxation has a scalar criterion at every fixed order.
The vanishing profile and the finite prefix modification may depend on
the desired tolerance; neither may depend on the target or the horizon. -/

variable {k g d c : ℕ} {a : Coin} {z : ℝ}

def Local (d c : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ b : Coin, ∃ e : ℕ → ℝ, ∃ z < ε,
    Tendsto b.p atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 z) ∧ Enveloped d c b e

theorem sufficient (hk : 2 ≤ k) (h : feasible k g) : Local (2*k+1) (2*g+1) := by
  obtain ⟨u,w,hw⟩ := h
  have hu : 0 < u := zero_lt_one.trans (mean_gt hk hw)
  intro ε hε
  let p := 1-min ε 1 / 2
  have hp : p ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by unfold p; linarith only [min_le_right ε (1:ℝ)],
     by unfold p; linarith only [lt_min hε (zero_lt_one : (0:ℝ)<1)]⟩
  have he : 1-p < ε := by unfold p; linarith only [min_le_left ε 1,hε]
  obtain ⟨z,hz,q,hq⟩ := spread hk hw hp
  have hx := mul_pos hu hp.1
  obtain ⟨a,ha,hs⟩ := soft_lift hx (hq.stable (by omega) hx)
  obtain ⟨b,e,hb,ht,hm⟩ := envelope (by omega) ha hs
  exact ⟨b,e,z,hz.trans_lt he,hb,ht,hm⟩

lemma Local.relax {d' c' : ℕ} (h : Local d c) (hd : d' ≤ d) (hc : c ≤ c') :
    Local d' c' := by
  intro ε hε
  obtain ⟨b,e,z,hz,hb,he,hs⟩ := h ε hε
  refine ⟨b,e,z,hz,hb,he,?_⟩
  intro n N
  obtain ⟨v,hv,hm,hh⟩ := hs n N
  exact ⟨v,hv.weaken fun _ h => ⟨h.1,h.2.trans hc⟩,
    fun _ hu hj => hm _ hu (hj.trans hd),hh⟩

def avg (g : ℕ) (p : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range (g+1), p i * fall j i

structure Approx (k g : ℕ) (ε : ℝ) (p : ℕ → ℝ) : Prop where
  bound : p ∈ Set.Icc (0 : ℕ → ℝ) 1
  zero : p 0 ≤ ε
  mass : avg g p 0 = 1
  step : ∀ j < k, (avg g p 1 - j*ε) * avg g p j ≤ avg g p (j+1) ∧
    avg g p (j+1) ≤ avg g p 1 * avg g p j

lemma odd_approx (hk : 1 ≤ k) {b : Coin} {e : ℕ → ℝ}
    (hs : Enveloped (2*k) (2*g+1) b e) (B : ℕ) (hB : ∀ i ≥ B, b.p i ≤ z)
    (he : e (2*B+1) ≤ z) : ∃ p, Approx k g z p := by
  let n := 2*B+1
  have ho : n%2=1 := by unfold n; omega
  have hu (i) (hi : i ∈ slots n) : b.prob n i ≤ z := by
    rw [slots,mem_range] at hi
    have hh : B ≤ n-i := by unfold n at *; omega
    exact (mul_le_of_le_one_left (b.pos _) (b.bound i)).trans (hB _ hh)
  obtain ⟨v,hv,hm,hh⟩ := hs n (n+1)
  let p := fun i => v.E fun F => atom i (count n F)
  have hc (j) (hj : j ≤ k) : avg g p j = Cubic.moment b j n := by
    rw [← vertex_fall (Nat.lt_succ_self _) hm j (by omega)]
    unfold avg p
    simp_rw [← Draw.scale_r]
    rw [← Draw.sum_E]
    apply hv.congr
    intro F hF
    have hx := hF.2
    rw [ordered] at hx
    have hq : count n F ∈ range (g+1) := mem_range.mpr (by omega)
    simp [atom,ite_mul,hq]
  refine ⟨p,⟨fun i => v.pos _ (by intro; unfold atom; split <;> norm_num),?_⟩,?_,?_,?_⟩
  · intro i
    change p i ≤ 1
    unfold p
    rw [← v.const 1]
    exact hv.mono fun F _ => by unfold atom; split <;> norm_num
  · have hx : p 0 = v.E (miss n) := by
      exact hv.congr fun F _ => by simp only [atom,miss,ordered,Moment.diag,ho]; simp
    rw [hx]
    exact (hh (Nat.lt_succ_self _)).trans he
  · rw [hc 0 (Nat.zero_le _),Cubic.moment_zero]
  · intro j hj
    rw [hc 1 hk,hc j hj.le,hc _ hj,Cubic.moment_one]
    exact b.fac_sandwich (subset_refl _) j hu

lemma approximate (hk : 1 ≤ k) (h : Local (2*k) (2*g+1)) (hε : 0 < z) :
    ∃ p, Approx k g z p := by
  obtain ⟨b,e,t,ht,hb,he,hs⟩ := h z hε
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((hb.eventually_le_const hε).and (he.eventually_le_const ht))
  exact odd_approx hk hs B (fun i hi => (hB i hi).1) (hB _ (by omega)).2

lemma approx_limit {p : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (ht : Tendsto a atTop (𝓝 p)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ i, Approx k g (e i) (a i)) : feasible k g := by
  have ha (j) := tendsto_pi_nhds.mp ht j
  have hp (j) : 0 ≤ p j := ge_of_tendsto' (ha j) fun i => (h i).bound.1 j
  have hz : p 0 = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' (ha 0) he fun i => (h i).zero) (hp 0)
  have hc (j) : Tendsto (fun i => avg g (a i) j) atTop (𝓝 (avg g p j)) :=
    tendsto_finsetSum _ fun t _ => (ha t).mul_const _
  have hm (j : ℕ) (hj : j ≤ k) : avg g p j = (avg g p 1)^j := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact tendsto_nhds_unique (hc 0)
        (tendsto_const_nhds.congr (fun i => (h i).mass.symm))
    | succ j ih =>
      have hl := le_of_tendsto_of_tendsto'
        (((hc 1).sub (he.const_mul (j:ℝ))).mul (hc j)) (hc (j+1))
        (fun i => ((h i).step j hj).1)
      have hr := le_of_tendsto_of_tendsto' (hc (j+1)) ((hc 1).mul (hc j))
        (fun i => ((h i).step j hj).2)
      rw [mul_zero,sub_zero] at hl
      rw [le_antisymm hr hl,ih (by omega),pow_succ']
  refine ⟨avg g p 1,fun i => p (i+1),fun _ _ => hp _,?_⟩
  intro j hj
  rw [← hm j hj,avg,sum_range_succ',hz,zero_mul,add_zero]

lemma recover_law (h : ∀ z : ℝ, 0 < z → ∃ p, Approx k g z p) : feasible k g := by
  let e (i : ℕ) := (1:ℝ)/(i+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp using fun i => h (e i) (by unfold e; positivity)
  obtain ⟨_,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (fun i => (hp i).bound)
  exact approx_limit ht (he.comp hφ.tendsto_atTop) (fun i => hp (φ i))

theorem necessary (hk : 1 ≤ k) (h : Local (2*k) (2*g+1)) : feasible k g :=
  recover_law (fun _ hz => approximate hk h hz)

/-- Exact, for every k ≥ 2. Arbitrary vertex queries, not just moments
of the count, cost no extra cap in the arbitrarily-small-miss regime. -/
theorem criterion (hk : 2 ≤ k) (hl : 2*k ≤ d) (hu : d ≤ 2*k+1) :
    Local d (2*g+1) ↔ feasible k g :=
  ⟨fun h => necessary (by omega) (h.relax hl le_rfl),
    fun h => (sufficient hk h).relax hu le_rfl⟩

theorem soft_low (hl : 4 ≤ d) (hu : d ≤ 7) : Local d (2*g+1) ↔ 4 ≤ g := by
  rw [criterion (k := d/2) (by omega) (by omega) (by omega)]
  exact low_threshold (by omega) (by omega)

theorem soft_high (hl : 8 ≤ d) (hu : d ≤ 11) : Local d (2*g+1) ↔ 8 ≤ g := by
  rw [criterion (k := d/2) (by omega) (by omega) (by omega)]
  exact high_threshold (by omega) (by omega)

theorem Local.no_density_certificate (h : Local d c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ f : ℕ → Bits → ℝ, (∀ n < 2*N, Minorant d c N n (f n)) →
      ∃ F ⊆ range N, ∑ n ∈ range (2*N), f n F < ε*N := by
  obtain ⟨b,e,_,hz,_,he,hb⟩ := h ε hε
  filter_upwards [he.cesaro.eventually_lt_const hz,eventually_gt_atTop 0] with N hn hn'
  intro f hf
  obtain ⟨F,hF,h⟩ := hb.choose hf
  rw [← div_eq_inv_mul,div_lt_iff₀ (by positivity)] at hn
  exact ⟨F,hF,h.trans_lt hn⟩

end Erdos749.Moment.Exposure
