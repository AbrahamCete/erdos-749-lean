import Erdos749.PrismMean

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

open Exposure

variable {k g d c : ℕ}

lemma Cheap.odd (hk : 1 ≤ k) (h : Cheap (2*k) (2*g+1)) :
    feasible k g := by
  apply recover_law
  intro z hz
  obtain ⟨b,e,hb,hs,hh⟩ := h (z/4) (by positivity)
  have he (n) : 0 ≤ e n := by
    obtain ⟨v,_,_,hv⟩ := hs n (n+1)
    exact (v.pos _ (by intro; unfold Exposure.miss; split <;> norm_num)).trans
      (hv (Nat.lt_succ_self _))
  obtain ⟨B,_,hN⟩ := ((hb.eventually_le_const hz).and
    (show ∀ᶠ i : ℕ in atTop, ∀ N ≥ 4*(i+1), ∑ n ∈ range N, e n < z/4*N by
      obtain ⟨M,hM⟩ := eventually_atTop.mp hh
      exact (eventually_ge_atTop M).mono fun i hi N hN => hM _ (by omega))).exists
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hb.eventually_le_const hz)
  let T := B+K+1
  let f (i : ℕ) := 2*(T+i)+1
  have hf : (range T).image f ⊆ range (4*T) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [mem_range] at hi ⊢
    unfold f
    omega
  have hsum : ∑ i ∈ range T, e (f i) < z*T := by
    have hu : Set.InjOn f ↑(range T) := fun i _ j _ h => by unfold f at h; omega
    rw [← sum_image hu]
    refine (sum_le_sum_of_subset_of_nonneg hf (fun i _ _ => he i)).trans_lt ?_
    have ht := hN (4*T) (by unfold T; omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at ht
    linarith
  by_contra ht
  have hg (i : ℕ) (_ : i ∈ range T) : z ≤ e (f i) := by
    by_contra! h'
    exact ht (odd_approx hk hs (T+i) (fun j hj => hK j (by unfold T at hj; omega)) h'.le)
  have hu := sum_le_sum hg
  rw [sum_const,nsmul_eq_mul,card_range,mul_comm] at hu
  exact hsum.not_ge hu

lemma enough (hk : 2 ≤ k) (h : feasible k g) : Cheap (2*k+1) (2*g) := by
  obtain ⟨u,w,hw⟩ := h
  have hu := mean_gt hk hw
  have hp : 0 < u := zero_lt_one.trans hu
  intro δ hδ
  let t := min δ ((u-1)/u) / 2
  have ht : 0 < t := half_pos (lt_min hδ (div_pos (by linarith) hp))
  have hl : t < δ := by unfold t; linarith only [min_le_left δ ((u-1)/u),hδ]
  have hh : t < (u-1)/u := by
    unfold t
    linarith only [min_le_right δ ((u-1)/u),div_pos (by linarith : 0 < u-1) hp]
  have ha : 1 ≤ u*(1-t) := by linarith only [(lt_div_iff₀ hp).mp hh]
  have hx : 0 < u*(1-t) := zero_lt_one.trans_le ha
  have hr : 1-t ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨pos_of_mul_pos_right hx hp.le,by linarith⟩
  obtain ⟨z,hz,w',hs⟩ := spread hk hw hr
  obtain ⟨p⟩ := parameters hx (hs.stable (by omega) hx)
  exact supply p (by omega) hs.fits ha hs.zero (by linarith)

/-- Arbitrary fixed vertex degree and *either parity* of the ordered
cap. With a Cesàro rather than pointwise price for misses, the diagonal
costs no extra unit. Separate local laws are not a single joint law. -/
theorem criterion (hk : 2 ≤ k) (hl : 2*k ≤ d) (hu : d ≤ 2*k+1)
    (hc : 2*g ≤ c) (hc' : c ≤ 2*g+1) :
    Cheap d c ↔ feasible k g :=
  ⟨fun h => (h.relax hl hc').odd (by omega),fun h => (enough hk h).relax hu hc⟩

theorem low (hl : 4 ≤ d) (hu : d ≤ 7) : Cheap d c ↔ 8 ≤ c := by
  rw [criterion (k := d/2) (g := c/2) (by omega) (by omega) (by omega) (by omega) (by omega),
    low_threshold (by omega) (by omega)]
  omega

theorem high (hl : 8 ≤ d) (hu : d ≤ 11) : Cheap d c ↔ 16 ≤ c := by
  rw [criterion (k := d/2) (g := c/2) (by omega) (by omega) (by omega) (by omega) (by omega),
    high_threshold (by omega) (by omega)]
  omega

theorem cap_eight {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ f : ℕ → Bits → ℝ, (∀ n < 2*N, Minorant 7 8 N n (f n)) →
      ∃ F ⊆ range N, ∑ n ∈ range (2*N), f n F < ε*N :=
  Cheap.no_density_certificate ((low (by decide : 4 ≤ 7) le_rfl).mpr le_rfl) hε

end Erdos749.Moment.Prism
