import Erdos749.MaskAvoid

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Janson

/-!
A target selects a single position in every independent row. Different
targets can choose equal positions. Count these collisions by coordinates.
-/

variable {X : Type} {q M k s : ℕ}

abbrev Chart (X : Type) (M k s : ℕ) := Fin M → Fin k → Fin s → X
abbrev Words (M k s : ℕ) := Fin M × (Fin k → Fin s)

def cells (f : Fin k → X) := univ.image (fun i => (i,f i))

def picks (f : Chart X M k s) (w : Words M k s) :=
  cells fun i => f w.1 i (w.2 i)

lemma mem_cells {f : Fin k → X} {i : Fin k} {x : X} :
    (i,x) ∈ cells f ↔ f i = x := by simp [cells]

lemma card_cells (f : Fin k → X) : (cells f).card = k := by
  rw [cells,card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.fst h

lemma card_picks (f : Chart X M k s) (w : Words M k s) :
    (picks f w).card = k := card_cells _

lemma total_picks (f : Chart X M k s) (q : ℕ) :
    total (picks f) q = M * (s:ℝ)^k * (q:ℝ)⁻¹ ^ k := by
  simp [total,rate,card_picks,Words]

lemma common_cells (f g : Fin k → X) :
    (cells f ∩ cells g).card = (univ.filter fun i => f i = g i).card := by
  have he : cells f ∩ cells g =
      (univ.filter fun i => f i = g i).image fun i => (i,f i) := by
    ext ⟨i,x⟩
    simp only [mem_inter,mem_cells,mem_image,mem_filter,mem_univ,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨hf,hg⟩
      exact ⟨i,hf.trans hg.symm,rfl,hf⟩
    · rintro ⟨j,hj,h,xj⟩
      subst j
      exact ⟨xj,hj.symm.trans xj⟩
  rw [he,card_image_of_injective]
  exact fun _ _ h => congrArg Prod.fst h

def pairPrice (q : ℕ) (S T : Finset X) : ℝ :=
  if Disjoint S T then 0 else rate q (S ∪ T)

lemma dependency_eq {I : Type} [Fintype I] (A : I → Finset X) (q : ℕ) :
    dependency A q = ∑ i, ∑ j, pairPrice q (A i) (A j) := by
  unfold dependency influence pairPrice
  simp only [sum_filter,ite_not]

lemma pow_le_surplus {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    x^n ≤ (1+x)^n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simp
    rw [pow_succ,pow_succ]
    have hu : 1 ≤ (1+x)^n := one_le_pow₀ (by linarith)
    linarith only [mul_le_mul_of_nonneg_right (ih (by omega)) hx,hu,hx]

def bonus (q : ℕ) (x y : X) : ℝ := if x = y then 1 + (q:ℝ) else 1

lemma pair_cells [NeZero q] (f g : Fin k → X) :
    pairPrice q (cells f) (cells g) ≤
      ((q:ℝ)⁻¹ ^ k)^2 * ((∏ i, bonus q (f i) (g i)) - 1) := by
  let t := (cells f ∩ cells g).card
  have he : ∏ i, bonus q (f i) (g i) = (1+(q:ℝ))^t := by
    unfold bonus
    rw [← prod_filter, prod_const, ← common_cells]
  rw [he,pairPrice]
  split
  next =>
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_pow₀ (by simp)))
  next hd =>
    have ht : 0 < t := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
    have hcard : (cells f ∪ cells g).card + t = k+k :=
      (card_union_add_card_inter _ _).trans (by rw [card_cells,card_cells])
    have ha : rate q (cells f ∪ cells g) = ((q:ℝ)⁻¹ ^ k)^2 * (q:ℝ)^t := by
      rw [sq,← pow_add,← hcard,pow_add,mul_assoc,← mul_pow,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q:ℝ) ≠ 0),one_pow,mul_one]
      rfl
    have hh := ha.trans_le (mul_le_mul_of_nonneg_left (pow_le_surplus (by positivity) ht) (sq_nonneg _))
    convert hh using 1
    congr!

end Erdos749.Janson
