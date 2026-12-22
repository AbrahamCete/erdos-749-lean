import Erdos749.FaultFocus

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {A : Set ℕ} {R₀ : Finset (Finset ℕ)}

/-- Any collection of possibly overlapping subsets of F, each using its
own decomposition and its own budget. No common order is assumed. -/
theorem portfolio (h : height F ≤ C) (hn : 2^depth C ≤ n)
    (D : Finset ℕ → ℕ)
    (hs : ∀ X ∈ R₀, X ⊆ F)
    (hc : ∀ X ∈ R₀, ∃ W : Tower X, Compressed W (D X) n) :
    2^(n/2^depth C)*(R₀.biUnion id).card ≤ (∑ X ∈ R₀, D X)*2^n := by
  apply (Nat.mul_le_mul_left _ (card_biUnion_le (t:=id))).trans
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro X hx
  obtain ⟨W,hw⟩ := hc X hx
  exact power ((height_mono (hs X hx)).trans h) hn hw

def Panel (F : Finset ℕ) (n b : ℕ) (R : Finset (Finset ℕ)) :=
  R.card ≤ 2^b ∧ ∀ X ∈ R, X ⊆ F ∧ ∃ W : Tower X, Compressed W (2^b) n

lemma panel_volume (h : height F ≤ C) (hn : 2^depth C ≤ n) (hp : Panel F n b R₀) :
    2^(n/2^depth C)*(R₀.biUnion id).card ≤ 2^(b+b)*2^n := by
  apply (portfolio h hn (fun _ => 2^b) (fun _ hx => (hp.2 _ hx).1)
    (fun _ hx => (hp.2 _ hx).2)).trans
  rw [sum_const,smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp.1)

theorem thin_part (h : height F ≤ C) (hn : 2^depth C ≤ n)
    (hs : 2^n ≤ 2^b*F.card) (hb : b*constant C ≤ n) (hp : Panel F n b R₀) :
    2^b*(R₀.biUnion id).card ≤ F.card := by
  have he : b+b+b+b ≤ n/2^depth C := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    unfold constant at hb
    convert hb using 1
    ring
  have hv := (Nat.mul_le_mul_right (R₀.biUnion id).card
    (Nat.pow_le_pow_right (by decide : 0 < 2) he)).trans (panel_volume h hn hp)
  have hc := hv.trans (Nat.mul_le_mul_left _ hs)
  rw [pow_add (2:ℕ) (b+b+b),pow_add (2:ℕ) (b+b) b,← mul_assoc (2^(b+b)) (2^b) F.card,
    mul_assoc (2^(b+b)*2^b)] at hc
  exact Nat.le_of_mul_le_mul_left hc (by positivity)

/-- Even exponentially many individually coded exceptions have
exponentially small relative mass along any putative subpower example. -/
theorem negligible (h : Abundant A) (hc : ∀ t, sumRep A t ≤ C) :
    ∀ᶠ n in atTop, ∀ R : Finset (Finset ℕ),
      Panel (box A (4^n)) n (n/constant C) R →
        2^(n/constant C)*(R.biUnion id).card ≤ (box A (4^n)).card := by
  filter_upwards [h (constant C) (by unfold constant;positivity),
    eventually_ge_atTop (2^depth C)] with n hs hn
  exact fun _ hp => thin_part (peak fun t _ => hc t) hn hs (Nat.div_mul_le_self ..) hp

end Erdos749.Fault
