import Erdos749.CrownSquare

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

lemma tests_join (X Y : V) : Marked.test X * Marked.test Y = Marked.test (X ∪ Y) := by
  ext F
  simp only [Pi.mul_apply,Marked.test,union_subset_iff]
  split <;> split <;> simp_all

lemma patch_one (a : Coin) (S) (h : X.card + Y.card ≤ 12) :
    Crown.patch a S (Marked.test X * wick a Y) =
      Crown.patch a S (Marked.test (X ∪ Y)) := by
  rw [wick_read,Finset.mul_sum,map_sum,sum_eq_single_of_mem Y (mem_powerset.mpr (subset_refl _))]
  · rw [mul_smul_comm,map_smul,tests_join,← two_mul,pow_mul,sdiff_self]
    norm_num [wt]
  intro Z hz hn
  have hh := mem_powerset.mp hz
  have he := card_lt_card (show Z ⊂ Y from ⟨hh,fun hu => hn (Subset.antisymm hh hu)⟩)
  rw [mul_smul_comm,tests_join,map_smul,
    Crown.patch_small a S ((card_union_le _ _).trans_lt (by omega)),smul_zero]

lemma patch_both (a : Coin) (S) (h : e.card + X.card + Y.card ≤ 12) :
    Crown.patch a S (Marked.test e * wick a X * wick a Y) =
      Crown.patch a S (Marked.test (X ∪ e ∪ Y)) := by
  rw [wick_read a X,Finset.mul_sum,Finset.sum_mul,map_sum,
    sum_eq_single_of_mem X (mem_powerset.mpr (subset_refl _))]
  · rw [mul_smul_comm,smul_mul_assoc,map_smul,tests_join,union_comm e X,
      patch_one a S (by have := card_union_le X e;omega),← two_mul,pow_mul,sdiff_self]
    norm_num [wt]
  intro Z hz hn
  have hh := mem_powerset.mp hz
  have he := card_lt_card (show Z ⊂ X from ⟨hh,fun hu => hn (Subset.antisymm hh hu)⟩)
  have hc := card_union_le e Z
  rw [mul_smul_comm,smul_mul_assoc,tests_join,map_smul,patch_one a S (by omega),
    Crown.patch_small a S ((card_union_le _ _).trans_lt (by omega)),smul_zero]

/-- At sizes seven and five every partition into hooks is crossed. In
particular there is no rank term or logarithmic summation on this row. -/
lemma slash (a : Coin) (hx : X ⊆ range N) (ht : T ⊆ range N) (he : X.card = 7)
    (hc : T.card = 5) (hd : Disjoint X T) (hy : Y ∈ (X ∪ T).powerset) :
    wt a T * Crown.shadow a Y ((X ∪ T) \ Y) ≤ Crown.bill a N 7 X T := by
  by_cases hh : Y.card = 6
  · have hh' := Crown.travel_all a hx ht (by omega) hd hy
      (by rintro rfl;omega) (by rintro rfl;omega)
    rw [he] at hh'
    exact hh'
  have hu : Crown.common Y ((X ∪ T) \ Y) = ∅ :=
    eq_empty_of_forall_notMem fun _ hi => hh (Crown.common_iff.mp hi).1.six
  rw [Crown.shadow,weightSum,hu,sum_empty,mul_zero]
  unfold Crown.bill weightSum; exact sum_nonneg fun D _ => wt_pos a D

lemma patch_price (a : Coin) (hs : X ⊆ range N) (ht : T ⊆ range N)
    (hx : X.card ≤ 7) (hc : T.card ≤ 5) :
    |Crown.patch a (range N) (Marked.test (X ∪ T))| ≤
      wt a X * (4096 * Crown.bill a N 7 X T) := by
  have hp := wt_pos a X
  have hb : 0 ≤ Crown.bill a N 7 X T := by
    unfold Crown.bill weightSum; exact sum_nonneg fun D _ => wt_pos a D
  by_cases hh : (X ∪ T).card < 12
  · rw [Crown.patch_small a _ hh,abs_zero]
    positivity
  have hu := card_union_le X T
  have he : X.card = 7 := by omega
  have hf : T.card = 5 := by omega
  have hd : Disjoint X T := card_union_eq_card_add_card.mp (by omega)
  have hw : (X ∪ T).card = 12 := by omega
  rw [Crown.patch_last a (union_subset hs ht) hw]
  split
  next =>
    rw [abs_of_nonneg (mul_nonneg (wt_pos a _) (Crown.toll_nn _ _)),
      show wt a (X ∪ T) = wt a X * wt a T from prod_union hd,mul_assoc,Crown.toll,mul_sum]
    apply mul_le_mul_of_nonneg_left _ hp
    apply (sum_le_card_nsmul _ _ _ fun Y hy => slash a hs ht he hf hd hy).trans
    rw [nsmul_eq_mul,card_powerset,hw]
    norm_num
  rw [abs_zero]
  positivity

end Erdos749.Moment.Halo
