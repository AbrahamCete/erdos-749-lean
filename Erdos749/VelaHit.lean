import Erdos749.VelaIdeal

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

lemma weight_le (a : Coin) (X) : Mosaic.weight a X ≤ wt a X :=
  mul_le_of_le_one_right (wt_pos _ _) (mass_bounds X).2

lemma test_weight (a : Coin) (hx : X ⊆ S) (hc : X.card ≤ R) :
    Mosaic.E a R S (Marked.test X) = Mosaic.weight a X := by
  rw [Mosaic.read _ hx,Mosaic.kernel,ite_eq_left hc]
  rfl

lemma exact_extension (a : Coin) (hi : i ∈ slots n) (hb : i ∉ banned (values X) X n) :
    Mosaic.weight a (extend n i X) = wt a X * bumped X n 1 * a.prob n i := by
  have he := fresh_ends hi hb
  have hh : impact X (extend n i X) n = 1 := by
    refine prod_eq_one fun m hm => ?_
    have hne := (mem_erase.mp hm).1
    unfold Mosaic.price
    apply ite_eq_left
    by_cases hw : m ∈ values X
    · rw [fresh_preserve hi hb hw hne]
    have hx : r X m = 0 := by
      by_contra ht; exact hw (rpos (by omega))
    have ht := fresh_new hw i n
    rw [shade,shade,ite_eq_left (show r X m < 8 by omega),
      ite_eq_left (show r (extend n i X) m < 8 by omega)]
  have hg := bump_change (grow X n i) (extend_r hi (fresh_missing hi hb)) 0
  rw [bumped_zero,hh,mul_one] at hg
  rw [Mosaic.weight,extend_wt a hi (away_old he.1) (away_old he.2),hg]
  ring

lemma one_hit (h : Sparse a δ σ) (X : V) (hi : i ∈ slots n) :
    |Mosaic.weight a (extend n i X) - ((if i ∈ hits n X then Mosaic.weight a X else 0)
      + wt a X * bumped X n 1 * a.prob n i)| ≤
        if i ∈ banned (values X) X n then wt a X * σ else 0 := by
  by_cases hb : i ∈ banned (values X) X n
  · rw [ite_eq_left hb]
    have hp := a.prob_pos n i
    have hu : a.prob n i ≤ σ := (mul_le_of_le_one_right (a.pos i)
      (a.bound (n-i))).trans (h.pointwise i)
    have h0 := mul_nonneg (mul_nonneg (wt_pos a X) (bumped_bounds X n 1).1) hp
    have h1 := mul_le_mul (mul_le_of_le_one_right (wt_pos a X) (bumped_bounds X n 1).2)
      hu hp (wt_pos a X)
    by_cases hh : i ∈ hits n X
    · have he := Subset.antisymm ((extend_test hi (subset_refl X)).mpr hh) (grow X n i)
      rw [ite_eq_left hh,he]
      exact abs_le.mpr (by constructor <;> linarith only [h1,h0])
    rw [ite_eq_right hh,zero_add]
    exact abs_le.mpr (by constructor <;>
      linarith only [h1,h0,(weight_le a _).trans (extend_small h hi hh),
        Mosaic.weight_nonneg a (extend n i X)])
  rw [ite_eq_right hb,ite_eq_right (fresh_missing hi hb),zero_add,exact_extension a hi hb,
    sub_self,abs_zero]

lemma strike (n : ℕ) (X : V) :
    strict n * Marked.test X = ∑ i ∈ slots n, Marked.test (extend n i X) := by
  funext F
  by_cases hh : X ⊆ F
  · simp only [Pi.mul_apply,Marked.test,ite_eq_left hh,mul_one,Finset.sum_apply]
    have he (i) (hi : i ∈ slots n) : extend n i X ⊆ F ↔ i ∈ F ∧ n-i ∈ F :=
      (extend_test hi hh).trans (by simp [hits,hi])
    rw [strict,count,hits,← sum_boole]
    exact sum_congr rfl fun i hi => by simp only [he i hi]
  have hx (i) : ¬ extend n i X ⊆ F := fun he => hh ((grow _ _ _).trans he)
  simp [Marked.test,Finset.sum_apply,hh,hx]

lemma pulse (h : Sparse a δ σ) (hx : X ⊆ range L) (hn : n < L)
    (hc : X.card ≤ 10) (hr : 12 ≤ R) :
    |Mosaic.E a R (range L) (strict n * Marked.test X) -
      ((count n X:ℝ)*Mosaic.weight a X + wt a X * bumped X n 1 * a.total n)| ≤
        2220*σ*wt a X := by
  have he : Mosaic.E a R (range L) (strict n * Marked.test X) =
      ∑ i ∈ slots n, Mosaic.weight a (extend n i X) := by
    rw [strike,map_sum]
    exact sum_congr rfl fun i hi => test_weight _ (in_range hx hn hi)
      (by have := size_grow X n i; omega)
  have hh : (count n X:ℝ)*Mosaic.weight a X =
      ∑ i ∈ slots n, if i ∈ hits n X then Mosaic.weight a X else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr (show hits n X ⊆ slots n from filter_subset _ _),
      sum_const,nsmul_eq_mul]
    rfl
  rw [he,hh,Coin.total,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun _ hi => one_hit h X hi).trans
  have ht := mul_nonneg (wt_pos a X) h.size_pos.le
  apply (tally _ _ ht).trans
  have hv : (values X).card ≤ 100 := (card_image₂_le _ _ _).trans (Nat.mul_le_mul hc hc)
  have hu : (banned (values X) X n).card ≤ 2220 :=
    (banned_size _ _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hc
      (Nat.mul_le_mul hv hc)) hv))
  exact (mul_le_mul_of_nonneg_right (show ((banned (values X) X n).card:ℝ) ≤ 2220 by
    exact_mod_cast hu) ht).trans_eq (by ring)

end Erdos749.Moment.Vela
