import Erdos749.BasaltWindows

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

variable {A : Set ℕ}

lemma salvage (hc : ∀ᶠ t in atTop, sumRep A t ≤ C) (ha : Abundant A)
    (hu : 0 < u) :
    ∀ᶠ n in atTop, ∃ F, F ⊆ box A (4^n) ∧ height F ≤ C ∧
      2^n ≤ 2^(n/u+1)*F.card := by
  obtain ⟨a,hs⟩ := eventually_atTop.mp hc
  let B : Set ℕ := {x | x ∈ A ∧ a ≤ x}
  have hb (t : ℕ) : sumRep B t ≤ C := by
    rcases t.lt_or_ge a with ht|ht
    · rw [sumRep_eq]
      have he : fibers B t = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        have h₁ := (mem_fibers.mp hz).1
        have h₂ : a ≤ z.1 := (mem_fibers.mp hz).2.1.2
        omega
      rw [he];simp
    refine le_trans ?_ (hs t ht)
    rw [sumRep_eq,sumRep_eq]
    exact card_le_card (fun z hz => mem_fibers.mpr
      ⟨(mem_fibers.mp hz).1,(mem_fibers.mp hz).2.1.1,(mem_fibers.mp hz).2.2.1⟩)
  filter_upwards [ha (2*u) (by positivity),eventually_ge_atTop (4*a)] with n hn hl
  have hh : box A (4^n) ⊆ box B (4^n) ∪ range a := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_box.mp hx
    rcases le_or_gt a x with h|h
    · exact mem_union_left _ (mem_box.mpr ⟨h₁,h₂,h⟩)
    · exact mem_union_right _ (mem_range.mpr h)
  have he := (card_le_card hh).trans (card_union_le ..)
  rw [card_range] at he
  have hi : n/(2*u)+2*a ≤ n := by
    have := (Nat.div_mul_le_self n (2*u))
    nlinarith [Nat.mul_le_mul_left (n/(2*u)) (show 2 ≤ 2*u by omega)]
  have hs' : 2*a ≤ (box A (4^n)).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(n/(2*u)) by positivity)
    refine le_trans ?_ hn
    calc
      _ ≤ 2^(n/(2*u)) * 2^(2*a) :=
        Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
      _ ≤ _ := by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) hi
  refine ⟨box B (4^n),fun x hx => mem_box.mpr
    ⟨(mem_box.mp hx).1,(mem_box.mp hx).2.1⟩,peak (fun t _ => hb t),hn.trans ?_⟩
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_left (by omega) hu)) (by omega)

theorem pressure (hc : ∀ᶠ t in atTop, sumRep A t ≤ C) (ha : Abundant A) (hw : 2 ≤ w) :
    ∀ᶠ n in atTop, let P := span w C
      n/(2*P) ≤ (exposed (box A (4^n)) n w (n/(4*P))).card := by
  let P := span w C
  have hp : 0 < P := by unfold P span;positivity
  filter_upwards [salvage hc ha (show 0 < 8*P by positivity),
    eventually_ge_atTop (24*P)] with n hn hl
  obtain ⟨F,hF,hc',hs⟩ := hn
  let M := n/(2*P)
  have hm : P*(2*M) ≤ n+1 := by
    rw [← mul_assoc,mul_comm P,mul_comm]
    exact (Nat.div_mul_le_self n _).trans (Nat.le_succ _)
  have hb : n/(8*P)+1+n/(4*P)+2 ≤ M := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*P)).mpr
    nlinarith [Nat.div_mul_le_self n (8*P),Nat.div_mul_le_self n (4*P)]
  refine (windows hc' hs hw hb hm).trans (card_le_card ?_)
  intro r hr
  exact mem_filter.mpr ⟨(mem_filter.mp hr).1,
    (mem_filter.mp hr).2.weaken hF le_rfl⟩

theorem eight (hc : ∀ᶠ t in atTop, sumRep A t ≤ 8) (ha : 0 < (A+A).lowerDensity) :
    ∀ᶠ n in atTop, n/54 ≤ (exposed (box A (4^n)) n 2 (n/108)).card := by
  have h := pressure hc (abundant_of_density ha) (show 2 ≤ 2 from le_rfl)
  simpa only [show span 2 8 = 27 by decide] using h

def hard (F : Finset ℕ) (n d : ℕ) :=
  (range (n+1)).filter fun r => ∀ (q : ℕ) (U : Finset ℕ),
    (∀ x ∈ F, ∃ u ∈ U, ∃ j < 4^r, x=u+q*j) → 2^(n-r+d) < U.card

theorem lines (hc : ∀ᶠ t in atTop, sumRep A t ≤ C) (ha : Abundant A) :
    ∀ᶠ n in atTop, let P := 3^(Nat.log 2 C)
      n/(2*P) ≤ (hard (box A (4^n)) n (n/(4*P))).card := by
  filter_upwards [pressure hc ha (show 2 ≤ 2 from le_rfl)] with n hn
  refine hn.trans (card_le_card ?_)
  intro r hr
  obtain ⟨hl,hh⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hl,fun q U h => hh.lines q h⟩

theorem eight_gap (hc : ∀ᶠ t in atTop, sumRep A t ≤ 8)
    (h : ∃ᶠ n in atTop, (hard (box A (4^n)) n (n/108)).card < n/54) :
    (A+A).lowerDensity = 0 ∧ ¬Abundant A := by
  have hn : ¬Abundant A := by
    intro ha
    obtain ⟨n,h',he⟩ := (h.and_eventually (lines hc ha)).exists
    exact h'.not_ge (by simpa only [show (3:ℕ)^(Nat.log 2 8)=27 by decide] using he)
  refine ⟨le_antisymm (le_of_not_gt (fun hd => hn (abundant_of_density hd))) ?_,hn⟩
  apply lower_from_partial
  filter_upwards with n
  rw [partial_eq,preCount];positivity

end Erdos749.Basalt
