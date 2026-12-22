import Erdos749.JuniperSpread

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Coordinatewise lifting. The same integer expression tree fills
all the selected prime fields simultaneously. -/

variable {F : Type} [Add F] [Mul F] [DecidableEq F]

def rise (A : Finset F) : ℕ → Finset F
  | 0 => A
  | i+1 => sun (rise A i)

lemma germinate [Fact p.Prime] {A : Finset (ZMod p)}
    (hr : 8 ≤ r) (ha : r^4 ≤ A.card) (hp : p ≤ r^j) :
    rise A j = univ := by
  have hp₀ : 0 < r := by omega
  have hu : 16 < p := by
    have hh := ha.trans ((card_le_univ A).trans_eq (ZMod.card _))
    exact (by decide : 16 < 8^4).trans_le ((Nat.pow_le_pow_left hr _).trans hh)
  have he (k : ℕ) : rise A k = univ ∨ r^(k+4) ≤ (rise A k).card := by
    induction k with
    | zero => exact Or.inr ha
    | succ k ih =>
      rw [rise]
      rcases ih with h|h
      · left; rw [h];apply bright; rw [card_univ,ZMod.card]; nlinarith
      by_cases hw : 16*p < (rise A k).card^2
      · exact Or.inl (bright hw)
      right
      have hv : 17*r^2 ≤ (rise A k).card :=
        (Nat.mul_le_mul_right (r^2) (show 17 ≤ r^2 by nlinarith)).trans
          (by rw [←pow_add]; exact (Nat.pow_le_pow_right hp₀ (by omega)).trans h)
      have hd : 2 ≤ (rise A k).card := by nlinarith
      have hh := boost hd (le_of_not_gt hw)
      rw [show k+1+4=k+4+1 by omega,pow_succ]
      apply le_trans (Nat.mul_le_mul_right r h)
      apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
      apply Nat.le_of_mul_le_mul_left _ (by decide : (0:ℕ) < 17)
      apply le_trans _ hh
      convert Nat.mul_le_mul_left ((rise A k).card^2) hv using 1
      ring
  rcases he j with h|h
  · exact h
  · have hc : r^j < r^(j+4) := Nat.pow_lt_pow_right (by omega) (by omega)
    exact False.elim ((hp.trans_lt hc).not_ge (h.trans ((card_le_univ _).trans_eq (ZMod.card _))))

abbrev Tray := (p : ℕ) → Finset (ZMod p)
def Lands (T : Finset ℕ) (W : Tray) (S : Finset ℕ) :=
  ∀ z : (p : ℕ) → ZMod p, (∀ p ∈ T, z p ∈ W p) →
    ∃ a ∈ S, ∀ p ∈ T, (a : ZMod p) = z p

variable {S T : Finset ℕ} {W : Tray}

lemma Lands.pair (h : Lands T W S) :
    Lands T (fun p => Juniper.pair (W p)) (Juniper.pair S) := by
  intro z hz
  have hh (p) (hp : p ∈ T) := mem_add.mp (hz p hp)
  choose! x hx y hy hs using hh
  obtain ⟨a,ha,ha'⟩ := h x hx
  obtain ⟨b,hb,hb'⟩ := h y hy
  exact ⟨_,add_mem_add ha hb,fun p hp => by rw [Nat.cast_add,ha' p hp,hb' p hp,hs p hp]⟩

lemma Lands.square (h : Lands T W S) : Lands T (fun p => W p * W p) (S*S) := by
  intro z hz
  have hh (p) (hp : p ∈ T) := mem_mul.mp (hz p hp)
  choose! x hx y hy hs using hh
  obtain ⟨a,ha,ha'⟩ := h x hx
  obtain ⟨b,hb,hb'⟩ := h y hy
  exact ⟨_,mul_mem_mul ha hb,fun p hp => by rw [Nat.cast_mul,ha' p hp,hb' p hp,hs p hp]⟩

lemma Lands.rise (h : Lands T W S) (k) :
    Lands T (fun p => Juniper.rise (W p) k) (Juniper.rise S k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.square.pair.pair.pair

end Erdos749.Juniper
