import Erdos749.LabelProduct

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
Ordinary mixed-radix digits have at most four signed differences at a
fixed integer displacement. This bound does not depend on radix size,
position, or the number of lower digits.
-/

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

variable {q m x y z : ℕ}

def digit (q m x : ℕ) : ℤ := ((x/q)%m : ℕ)

def borrow (m z : ℕ) : Finset ℤ := {↑(z%m),↑(z%m)-(m:ℤ)}

lemma borrow_card (m z : ℕ) : (borrow m z).card ≤ 2 := by
  refine (card_insert_le _ _).trans ?_
  simp

lemma shift_digit (hm : 0 < m) (y z : ℕ) :
    (↑((y+z)%m):ℤ) - ↑(y%m) ∈ borrow m z := by
  simp only [borrow,mem_insert,mem_singleton,Nat.add_mod y z m]
  have := Nat.mod_lt y hm
  have := Nat.mod_lt z hm
  by_cases h : y%m+z%m < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (not_lt.mp h),
      Nat.mod_eq_of_lt (by omega : y%m+z%m-m < m)]
    omega

def changes (q m z : ℕ) := borrow m (z/q) ∪ borrow m (z/q+1)

lemma changes_card (q m z : ℕ) : (changes q m z).card ≤ 4 :=
  (card_union_le _ _).trans (Nat.add_le_add (borrow_card _ _) (borrow_card _ _))

lemma difference_digit (hq : 0 < q) (hm : 0 < m) (y z : ℕ) :
    digit q m (y+z)-digit q m y ∈ changes q m z := by
  unfold changes digit
  rw [Nat.add_div hq]
  split
  · rw [add_assoc]
    exact mem_union_right _ (shift_digit hm _ _)
  · rw [add_zero]
    exact mem_union_left _ (shift_digit hm _ _)

lemma digit_carries {w b : α → ℕ} (hw : ∀ c ∈ I, 0 < w c) (hb : ∀ c ∈ I, 0 < b c) :
    carries A I (fun c => digit (w c) (b c)) 4 := by
  intro c hc a d
  by_cases h : a ≤ d
  · refine ⟨changes _ _ (d-a),changes_card (w c) (b c) _,?_⟩
    intro x _ y _ he
    rw [show x = y+(d-a) by omega]
    exact difference_digit (hw c hc) (hb c hc) _ _
  · refine ⟨(changes (w c) (b c) (a-d)).image Neg.neg,
      card_image_le.trans (changes_card _ _ _),?_⟩
    intro x _ y _ he
    rw [show y = x+(a-d) by omega]
    exact mem_image.mpr ⟨_,difference_digit (hw c hc) (hb c hc) _ _,neg_sub _ _⟩

def weight (b : ℕ → ℕ) (i : ℕ) := ∏ j ∈ range i, b j

def place (b : ℕ → ℕ) (i x : ℕ) := digit (weight b i) (b i) x

lemma weight_step (b : ℕ → ℕ) (i : ℕ) : weight b (i+1) = weight b i*b i :=
  prod_range_succ _ _

lemma quotient_step {b : ℕ → ℕ} (h : place b i x = place b i y)
    (ht : x/weight b (i+1) = y/weight b (i+1)) :
    x/weight b i = y/weight b i := by
  unfold place digit at h
  rw [weight_step,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at ht
  have h₁ := Nat.mod_add_div (x/weight b i) (b i)
  have h₂ := Nat.mod_add_div (y/weight b i) (b i)
  rw [ht] at h₁
  omega

lemma digit_separates {b : ℕ → ℕ} (h : A ⊆ range (weight b r)) :
    separates A (range r) (place b) := by
  intro x hx y hy he
  have hu : x/weight b r = y/weight b r := by
    rw [Nat.div_eq_of_lt (mem_range.mp (h hx)),Nat.div_eq_of_lt (mem_range.mp (h hy))]
  clear h hx hy
  induction r with
  | zero => simpa [weight] using hu
  | succ r ih =>
    exact ih (fun c hc => he c (range_mono (Nat.le_succ _) hc))
      (quotient_step (he r (mem_range.mpr (Nat.lt_succ_self _))) hu)

theorem digit_model {b : ℕ → ℕ} (h : A ⊆ range (weight b r))
    (hb : ∀ c ∈ range r, 0 < b c) (ht : ∀ c ∈ range r, thin (place b c '' (A : Set ℕ)) g) :
    Model A (range r) (place b) (4*g) := by
  have hw (c) (hc : c ∈ range r) : 0 < weight b c :=
    prod_pos fun i hi => hb i (range_mono (mem_range.mp hc).le hi)
  exact carried (digit_separates h) (digit_carries hw hb)
    (B := fun c => place b c '' (A : Set ℕ)) ht
    (fun c _ x hx => Set.mem_image_of_mem _ hx)

end Erdos749.Label
