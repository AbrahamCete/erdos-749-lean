import Erdos749.VelaSlot

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Vela

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

  {μ β : ℝ}
  {w : Draw}

lemma Band.hpos (h : Band μ β) : 0 < μ := by linarith [h.low]

def normalized (h : Band (a.total n) β) : Draw where
  S := slots n
  p i := a.prob n i / a.total n
  nn i := div_nonneg (a.prob_pos _ _) h.hpos.le
  unit := by
    rw [← sum_div]
    exact div_self h.hpos.ne'

lemma normalized_bound (h : Band (a.total n) β) (hs : Sparse a δ σ) (i) :
    (normalized h).p i ≤ σ := by
  apply (div_le_self (a.prob_pos n i) h.low.le).trans
  exact (mul_le_of_le_one_right (a.pos i) (a.bound (n-i))).trans (hs.pointwise i)

def ideal (h : Band (a.total n) β) (U : V) : Matrix := fun X Y =>
  wt a U * Trace.blend (seq (a.total n) β) (normalized h)
    (feature (hits n X)) (feature (hits n Y))

lemma ideal_psd (h : Band (a.total n) β) (C : Finset V) (U : V) :
    PSD C (ideal h U) :=
  (Trace.Band_psd h C (normalized h) (fun X => feature (hits n X))).scale (wt_pos a U)

lemma normal_wt (h : Band (a.total n) β) (hx : extra n X = U) :
    wt a U * weight (normalized h) (hits n X) * (a.total n)^(count n X) = wt a X := by
  rw [spread a hx]
  simp only [weight,normalized,prod_div_distrib,prod_const,count]
  rw [mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ h.hpos.ne')]

lemma ideal_close (h : Band (a.total n) β) (hs : Sparse a δ σ) (hs' : σ ≤ 1)
    (hx : X ∈ mini N n U) (hy : Y ∈ mini N n U) :
    |ideal h U X Y - wt a (X ∪ Y) * factor (a.total n) β (count n (X ∪ Y))| ≤
      192*σ*wt a (X ∪ Y) := by
  obtain ⟨h1,h2⟩ := mini_iff.mp hx
  obtain ⟨h3,h4⟩ := mini_iff.mp hy
  have hh : hits n X ⊆ (normalized h).S := filter_subset _ _
  have hk : hits n Y ⊆ (normalized h).S := filter_subset _ _
  have he := noise h (normalized_bound h hs) hs.size_pos.le hs' hh hk (two_slots h1 n) (two_slots h3 n)
  rw [← hit_union h2 h4] at he
  have ha := normal_wt h (left_union h2 h4)
  have hc : wt a U * weight (normalized h) (hits n (X ∪ Y)) ≤ wt a (X ∪ Y) := by
    apply le_trans _ ha.le
    exact le_mul_of_one_le_right (mul_nonneg (wt_pos _ _) (weight_nonneg _ _))
      (one_le_pow₀ h.low.le)
  unfold ideal
  rw [← ha,mul_assoc _ (_ ^ _),mul_assoc (wt a U),← mul_sub,abs_mul,abs_of_nonneg (wt_pos _ _)]
  rw [ha]
  apply (mul_le_mul_of_nonneg_left he (wt_pos _ _)).trans
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc
    (mul_nonneg (by norm_num) hs.size_pos.le))

end Erdos749.Moment.Vela
