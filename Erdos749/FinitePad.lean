import Erdos749.FiniteLimit

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.FiniteTest

/-!
Finite initial exceptions do not affect the existential cap: add the
whole initial interval. This is what makes a test starting at prefix
one, with no free threshold parameter, equivalent to the original goal.
-/

variable {k C T : ℕ} {A : Set ℕ}

def limited (A : Set ℕ) (C : ℕ) := ∀ n, sumRep A n ≤ C

def bounded (A : Set ℕ) :=
  ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ)))

lemma bounded_iff : bounded A ↔ ∃ C, limited A C := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := cap_of_bigO h
    exact ⟨⌈B⌉₊,fun n => Nat.cast_le.mp ((hB n).trans (Nat.le_ceil B))⟩
  · rintro ⟨C,hC⟩
    apply Asymptotics.IsBigO.of_bound (C:ℝ)
    apply Eventually.of_forall
    intro n
    simpa [Real.norm_eq_abs] using (Nat.cast_le (α := ℝ)).mpr (hC n)

def pad (T : ℕ) (A : Set ℕ) := A ∪ Set.Iio T

lemma ways_card_left (D F : Finset ℕ) (n : ℕ) : ways D F n ≤ D.card := by
  refine card_le_card_of_injOn Prod.fst (fun _ h => (mem_solutions.mp h).1.1) ?_
  intro p hp t ht h
  have := (mem_solutions.mp hp).2
  have := (mem_solutions.mp ht).2
  exact Prod.ext h (by omega)

lemma limited.pad (hc : limited A C) (T : ℕ) : limited (pad T A) (C+3*T) := by
  intro n
  let D := box A (n+1)
  have he : box (FiniteTest.pad T A) (n+1) ⊆ D ∪ range T := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_box.mp hi
    rcases hu with hu | hu
    · exact mem_union_left _ (mem_box.mpr ⟨hl,hu⟩)
    · exact mem_union_right _ (mem_range.mpr hu)
  rw [← (clipped _ (by omega : n < n+1)).1]
  apply (ways_mono he he _).trans
  apply (ways_union_left _ _ _ _).trans
  apply (Nat.add_le_add (ways_union _ _ _ _) (ways_union _ _ _ _)).trans
  have hh (S : Finset ℕ) : ways (range T) S n ≤ T :=
    (ways_card_left _ _ _).trans_eq (card_range _)
  have hd : ways D D n ≤ C := (clipped _ (by omega : n < n+1)).1.le.trans (hc n)
  rw [ways_comm D (range T)]
  linarith only [hh D,hh (range T),hd]

lemma pad_sum (T : ℕ) (A : Set ℕ) :
    A+A ⊆ pad T A + pad T A := by
  intro n hn
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hn
  exact Set.mem_add.mpr ⟨x,.inl hx,y,.inl hy,rfl⟩

lemma pad_full (A : Set ℕ) {n T : ℕ} (h : n < T) :
    n ∈ pad T A + pad T A :=
  Set.mem_add.mpr ⟨n,.inr h,0,.inr (show 0 < T by omega),add_zero n⟩

lemma complement (S : Set ℕ) (n : ℕ) :
    preCount S n + ((box Sᶜ n).card : ℝ) = n := by
  have he : (box S n).card + (box Sᶜ n).card = n := by
    simpa [box] using card_filter_add_card_filter_not (s := range n) (· ∈ S)
  unfold preCount
  exact_mod_cast he

lemma holes_iff (hk : 0 < k) (A : Set ℕ) (n : ℕ) :
    k*(box (A+A)ᶜ n).card ≤ n ↔ (1-1/(k:ℝ))*n ≤ preCount (A+A) n := by
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hh : (k:ℝ)*(box (A+A)ᶜ n).card ≤ n ↔
      (1-1/(k:ℝ))*n ≤ preCount (A+A) n := by
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    rw [sub_le_comm, le_div_iff₀ hk₀, mul_comm _ (k:ℝ)]
    rw [show (n:ℝ)-preCount (A+A) n = (box (A+A)ᶜ n).card by
      linarith only [complement (A+A) n]]
  rw [← hh]
  norm_cast

lemma pad_coverage (A : Set ℕ) {n T : ℕ}
    (h : T ≤ n → k*(box (A+A)ᶜ n).card ≤ n) :
    k*(box (pad T A + pad T A)ᶜ n).card ≤ n := by
  by_cases hn : T ≤ n
  · refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (h hn)
    intro i hi
    obtain ⟨hl,hu⟩ := mem_box.mp hi
    exact mem_box.mpr ⟨hl,fun hm => hu (pad_sum T A hm)⟩
  · have he : box (pad T A + pad T A)ᶜ n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hl,hu⟩ := mem_box.mp hi
      exact hu (pad_full A (by omega))
    simp [he]

end Erdos749.FiniteTest
