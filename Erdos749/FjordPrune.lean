import Erdos749.FjordSchedules

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Deleting *indices*, not individual representations, makes the whole
prefix cap small. The price is measured in missing geometric shells. -/

variable {F : Calendar} {H J : ℕ} {D B : ℕ → ℕ}
open scoped Pointwise

def trim (J : ℕ) (F : Calendar) : Set ℕ :=
  {i | load F i ≤ fuel (2*(rootCost J+1)) (band i)}

/-- A shell is counted as missing if even a single target fails. -/
def gaps (A : Set ℕ) (n : ℕ) :=
  (range n).filter (fun i => ∃ t ∈ shell i, t ∉ A+A)

lemma Book.gap_count (h : Book C J D B F) (I : Set ℕ) (n : ℕ) :
    (gaps (realize F I) n).card ≤ (box Iᶜ n).card := by
  apply card_le_card_of_injOn (fun i => i-2)
  · intro i hi
    obtain ⟨hi,t,ht,hh⟩ := mem_filter.mp hi
    have hu : 16 ≤ t := le_of_not_gt (fun hl => hh (FiniteTest.pad_full _ hl))
    have h₀ : 2 ≤ i := (Nat.le_log_of_pow_le (by decide : 1 < 4) hu).trans_eq (shell_index ht)
    refine mem_box.mpr ⟨by dsimp only; have := mem_range.mp hi; omega,fun he => ?_⟩
    exact hh (h.hits_shell (n:=i-2) he (by rwa [Nat.sub_add_cancel h₀]))
  intro i hi j hj he
  obtain ⟨_,x,hx,hx'⟩ := mem_filter.mp hi
  obtain ⟨_,y,hy,hy'⟩ := mem_filter.mp hj
  have hx₀ : 16 ≤ x := le_of_not_gt (fun hl => hx' (FiniteTest.pad_full _ hl))
  have hy₀ : 16 ≤ y := le_of_not_gt (fun hl => hy' (FiniteTest.pad_full _ hl))
  have hi' : 2 ≤ i := (Nat.le_log_of_pow_le (by decide : 1 < 4) hx₀).trans_eq (shell_index hx)
  have hj' : 2 ≤ j := (Nat.le_log_of_pow_le (by decide : 1 < 4) hy₀).trans_eq (shell_index hy)
  dsimp only at he
  omega

lemma height_half (m : ℕ) : height m ≤ m/2+2 := by
  have hh := Nat.sqrt_le m
  unfold height
  have : 2*m.sqrt ≤ m+1 := by nlinarith [sq_nonneg ((m.sqrt:ℤ)-1)]
  omega

lemma height_double (h : m/2 ≤ n) : height m ≤ 2*height n := by
  have hu := height_square n
  exact Nat.sqrt_lt.mpr (by nlinarith [show m ≤ 2*n+1 by omega])

lemma trim_early (m : ℕ) : 2^(m/2)*fuel 1 m ≤ 4*2^m := by
  rw [fuel,one_mul,← pow_add,show (4:ℕ)=2^2 by rfl,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := height_half m; omega)

lemma trim_late (h : i ∉ trim J F) (hi : 2^(m/2) ≤ i) :
    fuel (rootCost J) m*fuel 1 m ≤ load F i := by
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hi
  rw [← fuel_add]
  refine le_trans ?_ (not_le.mp h).le
  unfold fuel
  refine Nat.pow_le_pow_right (by decide) ?_
  rw [mul_comm 2, mul_assoc]
  exact Nat.mul_le_mul_left _ (height_double hl)

lemma Book.bad (h : Book C J height height F) (m : ℕ) :
    (box (trim J F)ᶜ (2^m)).card * fuel 1 m ≤ 5*2^m := by
  let X := box (trim J F)ᶜ (2^m)
  let Y := X.filter (fun i => 2^(m/2) ≤ i)
  have he : X ⊆ range (2^(m/2)) ∪ Y := by
    intro i hi
    rcases lt_or_ge i (2^(m/2)) with hl|hl
    · exact mem_union_left _ (mem_range.mpr hl)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,hl⟩)
  have h₁ : Y.card * (fuel (rootCost J) m * fuel 1 m) ≤ fuel (rootCost J) m * 2^m := by
    calc
      _ = ∑ _ ∈ Y, fuel (rootCost J) m * fuel 1 m := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ Y, load F i := sum_le_sum (fun i hi => by
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        exact trim_late (mem_box.mp hi).2 he)
      _ ≤ totalLoad F (2^m) := sum_le_sum_of_subset_of_nonneg
        ((filter_subset ..).trans (box_range ..)) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := (h m).sum.trans (Nat.mul_le_mul_right _ (root_allowance ..))
  rw [mul_left_comm] at h₁
  have h₂ := Nat.le_of_mul_le_mul_left h₁ (fuel_pos ..)
  have h₃ := (card_le_card he).trans (card_union_le ..)
  rw [card_range] at h₃
  refine (Nat.mul_le_mul_right _ h₃).trans ?_
  rw [add_mul]
  have := trim_early m
  omega

lemma Book.trim_cap (h : Book C J height height F) (t : ℕ) (ht : t < 4^(2^m)) :
    sumRep (realize F (trim J F)) t ≤ fuel (544+2*(rootCost J+1)) m := by
  let K := 2*(rootCost J+1)
  have hx : Nat.log 4 t < 2^m := by
    by_cases hz : t = 0
    · rw [hz,Nat.log_zero_right]; positivity
    exact Nat.log_lt_of_lt_pow hz ht
  have hp (i : ℕ) (hi : i ≤ Nat.log 4 t) (he : i ∈ trim J F) : load F i ≤ fuel K m :=
    le_trans he (fuel_mono le_rfl ((band_mono (hi.trans hx.le)).trans_eq (band_pow m)))
  refine (h.point _ t hp).trans ?_
  rw [fuel_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (fuel_absorb ..))
  have := fuel_pos K m
  change 512*fuel K m+32 ≤ 544*fuel K m
  omega

/-- A fixed infinite set, one subpower-of-log uniform cap on *every*
prefix, and a quantitative bound on all geometric shells with any hole.
The cap is not constant. The conclusion is not natural lower density. -/
theorem pruned :
    ∃ (A : Set ℕ) (K : ℕ),
      (∀ m t : ℕ, t < 4^(2^m) → sumRep A t ≤ fuel K m) ∧
      (∀ m : ℕ, (gaps A (2^m)).card * 2^(m.sqrt+1) ≤ 5*2^m) := by
  obtain ⟨C,J,hr⟩ := resources
  obtain ⟨F,h⟩ := calendar hr root_schedule
  refine ⟨realize F (trim J F),_,fun _ t ht => h.trim_cap t ht,fun m => ?_⟩
  have hh := (Nat.mul_le_mul_right _ (h.gap_count (trim J F) (2^m))).trans (h.bad m)
  simpa only [fuel,one_mul,height] using hh

end Erdos749.Fjord
