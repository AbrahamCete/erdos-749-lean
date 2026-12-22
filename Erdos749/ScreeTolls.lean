import Erdos749.ScreeGram

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

/-! Discount the first hit at every displacement. The removed energy
includes every swap of the two entries of a non-diagonal sum. -/

def skip (F : Finset ℕ) (d : ℕ) := max 0 (load F d - 1)

lemma toll (F : Finset ℕ) (d : ℕ) : (skip F d)^2 + load F d ≤ (load F d)^2 := by
  unfold skip load
  rcases Nat.eq_zero_or_pos (hits F d).card with he|he
  · simp [he]
  have hh : (1:ℝ) ≤ (hits F d).card := by exact_mod_cast he
  rw [max_eq_right (by linarith)]
  linarith

def pool (F : Finset ℕ) := (F ×ˢ F).image (fun p => p.1-p.2)

lemma origin (F : Finset ℕ) : F.card^2 ≤ F.card + 2 * ∑ d ∈ pool F, (hits F d).card := by
  have hh : Stencil F (fun _ => 0) (pool F) :=
    fun x hx y hy _ _ => mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩
  have he := pairs_upper hh
  simpa [Basalt.pairs,sq] using he

theorem rebate (hc : height F ≤ C) (S : Finset ℕ) :
    2 * ∑ d ∈ S, (skip F d)^2 ≤ ((C-2:ℕ):ℝ) * (F.card:ℝ)^2 + F.card := by
  let W := S ∪ pool F
  have hh : (F.card:ℝ)^2 ≤ F.card + 2 * ∑ d ∈ W, load F d := by
    have he := (origin F).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (sum_le_sum_of_subset_of_nonneg (show pool F ⊆ W from subset_union_right)
        (fun _ _ _ => Nat.zero_le _))) _)
    unfold load; exact_mod_cast he
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (show S ⊆ W from subset_union_left)
      (fun i _ _ => sq_nonneg (skip F i))) (by norm_num : (0:ℝ) ≤ 2)) ?_
  have hw := sum_le_sum (s:=W) (fun d _ => toll F d)
  rw [sum_add_distrib] at hw
  have hC : ((C-1:ℕ):ℝ) ≤ ((C-2:ℕ):ℝ) + 1 := by exact_mod_cast (show C-1 ≤ C-2+1 by omega)
  linarith only [hw,hh,diagonal hc W,mul_le_mul_of_nonneg_left hC (sq_nonneg (F.card:ℝ))]

variable {I : Finset ℕ} {Y : ℕ → Finset ℕ}

def test (Y : ℕ → Finset ℕ) (i x : ℕ) : ℝ := if x ∈ Y i then 1 else 0

lemma test_window (h : ∀ i ∈ I, (Y i).card ≤ 4^i) :
    Window (I.biUnion Y) I (test Y) := by
  refine ⟨fun _ _ _ _ => by unfold test;split <;> norm_num,
    fun _ _ _ _ => by unfold test;split <;> norm_num,?_⟩
  intro i hi
  unfold test
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card (show {x ∈ I.biUnion Y | x ∈ Y i} ⊆ Y i from
    fun _ hx => (mem_filter.mp hx).2)).trans (h i hi)

def bill (Y : ℕ → Finset ℕ) (f : ℕ → ℝ) (i : ℕ) := (∑ x ∈ Y i, f x)/2^i

lemma price (h : ∀ i ∈ I, (Y i).card ≤ 4^i) {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d) :
    ∑ i ∈ I, bill Y f i ^ 2 ≤ 3 * ∑ d ∈ I.biUnion Y, f d ^ 2 := by
  refine le_trans (le_of_eq ?_) ((test_window h).bessel (f:=f) (fun d _ => hf d))
  refine sum_congr rfl fun i hi => congrArg (·^2) ?_
  unfold bill readout ray test
  have he : {x ∈ I.biUnion Y | x ∈ Y i} = Y i := by
    ext x;exact mem_filter.trans (and_iff_right_of_imp fun hx => mem_biUnion.mpr ⟨i,hi,hx⟩)
  simp only [← mul_div_assoc,mul_ite,mul_one,mul_zero,← sum_div,← sum_filter,he]

/-- At every scale the test can take the most popular 4^i differences
of the final set, independently and with unrestricted overlap. -/
theorem tolls (hc : height F ≤ C) (h : ∀ i ∈ I, (Y i).card ≤ 4^i) :
    2 * ∑ i ∈ I, bill Y (skip F) i ^ 2 ≤
      3 * (((C-2:ℕ):ℝ) * (F.card:ℝ)^2 + F.card) := by
  linarith only [price h (f:=skip F) (fun _ => le_max_left ..),rebate hc (I.biUnion Y)]

end Erdos749.Scree
