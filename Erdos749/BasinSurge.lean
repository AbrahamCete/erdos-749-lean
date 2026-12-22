import Erdos749.BasinGlobal

/-! A shell counts as expensive if even a single target inside it
exceeds the strong budget. Only the two ends of a run can do this. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

variable (h : Route S Z c)


def rough (A : Set ℕ) (n : ℕ) : Prop :=
  ∃ t, 2^n ≤ t ∧ t < 2^(n+1) ∧ n^4007 < (sumRep A t)^4008

def surges (A : Set ℕ) (L : ℕ) := (range L).filter (rough A)

lemma surge : n ∈ surges A l ↔ n < l ∧ rough A n := by
  simp only [surges,mem_filter,mem_range]

include h
set_option exponentiation.threshold 4096 in
lemma Route.smooth (hl : S i+65*amp (epoch (S i)) ≤ n) (hu : n < S (i+1)-9) :
    ¬ rough (stream Z) n := by
  rintro ⟨t,ht,ht',he⟩
  have hh : clearAt (S i) (epoch (S i)) ≤ t :=
    (Nat.pow_le_pow_right (by decide) hl).trans ht
  have hh' : t < first (S (i+1)) :=
    ht'.trans_le (Nat.pow_le_pow_right (by decide) hu)
  have hc := (h.rep _ hh').trans ((h.stages _).tail t hh)
  have hs : scale (epoch (S i)) ≤ n := by have := (h.live i).spacing; omega
  exact he.not_ge ((Nat.pow_le_pow_left hc _).trans
    ((powered _).trans (Nat.pow_le_pow_left hs _)))

lemma Route.charge (i : ℕ) :
    #(surges (stream Z) (S (i+1))) ≤ #(surges (stream Z) (S i)) + 129*amp (epoch (S i)) := by
  let e := epoch (S i)
  have hh : surges (stream Z) (S (i+1)) ⊆
      surges (stream Z) (S i) ∪
        (Ico (S i) (S i+65*amp e) ∪ Ico (S (i+1)-9) (S (i+1))) := by
    intro x hx
    obtain ⟨hu,hr⟩ := surge.mp hx
    rw [mem_union,surge,mem_union,mem_Ico,mem_Ico]
    rcases lt_or_ge x (S i) with h₁|h₁
    · exact Or.inl ⟨h₁,hr⟩
    rcases lt_or_ge x (S i+65*amp e) with h₂|h₂
    · exact Or.inr (Or.inl ⟨h₁,h₂⟩)
    exact Or.inr (Or.inr ⟨le_of_not_gt fun h₃ => h.smooth h₂ h₃ hr,hu⟩)
  apply (card_le_card hh).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply (card_union_le ..).trans
  rw [Nat.card_Ico,Nat.card_Ico]
  have := (h.live i).comfort.1
  unfold e
  omega

omit h in
lemma earns_now (h : Window (epoch s) s) :
    Inlet.credit s + 129*amp (epoch s) ≤ Inlet.credit (nextCut s) := by
  let e := epoch s
  have hz : Inlet.reserve s e + amp e/4 ≤ Inlet.reserve (nextCut s) (epoch (nextCut s)) := by
    rcases (epoch_mono (moves h).le).eq_or_lt with he|he
    · rw [← he]
      change Inlet.reserve s e + amp e/4 ≤ Inlet.reserve (s+Inlet.span e) e
      rw [Inlet.reserve,Inlet.reserve,add_assoc]
      apply Nat.add_le_add_left
      rw [Nat.le_div_iff_mul_le (show 0 < unitCost e from Nat.two_pow_pos _),add_mul]
      have h₁ := Nat.div_mul_le_self s (unitCost e)
      have h₂ : amp e/4*unitCost e ≤ Inlet.span e := by
        rw [Inlet.span,Nat.le_div_iff_mul_le (by decide),mul_right_comm,← units]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      omega
    · exact reserve_raise h he _
  have := h.comfort.1
  unfold e at hz
  unfold Inlet.credit
  omega

lemma Route.reckon (i : ℕ) :
    #(surges (stream Z) (S i)) ≤ S 0 + Inlet.credit (S i) := by
  induction i with
  | zero =>
    have hh : surges (stream Z) (S 0) ⊆ range (S 0) := filter_subset ..
    exact (card_le_card hh).trans ((card_range _).le.trans (Nat.le_add_right ..))
  | succ i ih =>
    refine (h.charge i).trans ((Nat.add_le_add_right ih _).trans ?_)
    rw [add_assoc,h.next i]
    exact Nat.add_le_add_left (earns_now (h.live i)) _

lemma Route.tally (hn : S 0 ≤ n) :
    #(surges (stream Z) n) ≤ S 0 + 2^1046*amp (epoch n) := by
  obtain ⟨i,hl,hu⟩ := h.segment hn
  have hh : surges (stream Z) n ⊆ surges (stream Z) (S (i+1)) :=
    fun _ hx => surge.mpr ⟨(surge.mp hx).1.trans hu,(surge.mp hx).2⟩
  refine ((card_le_card hh).trans (h.reckon (i+1))).trans (Nat.add_le_add_left ?_ _)
  have ha := (h.ratio i).trans (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (epoch_mono hl)))
  refine (Nat.mul_le_mul_left 1024 (reserve_upper (h.live _))).trans ?_
  refine (Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_left _ ha)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

set_option exponentiation.threshold 2048 in
lemma Route.sparse :
    ∀ᶠ n in atTop, #(surges (stream Z) n)^1002 ≤ (2^1047)^1002*n := by
  filter_upwards [eventually_ge_atTop (S 0),
    eventually_ge_atTop (threshold (S 0 + 2048))] with n hn ht
  have hw := epoch_window (by omega : 2048 ≤ S 0+2048) ht
  have ha : S 0 ≤ amp (epoch n) :=
    (show S 0 ≤ epoch n by have := threshold_le ht; omega).trans Nat.lt_two_pow_self.le
  have hh : S 0+2^1046*amp (epoch n) ≤ 2^1047*amp (epoch n) := by
    refine (Nat.add_le_add_right ha _).trans ?_
    rw [← one_add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  apply (Nat.pow_le_pow_left ((h.tally hn).trans hh) 1002).trans
  rw [mul_pow,← scale_id]
  exact Nat.mul_le_mul_left _ (by have := hw.spacing; omega)

end Erdos749.Basin
