import Erdos749.BasaltStencil

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

variable {p : ℕ → ℕ}

lemma pairs_gain (h : Stencil F p S) (hL : 2*(F.image p).card ≤ F.card) :
    F.card^2 ≤ 4 * (F.image p).card * ∑ d ∈ S, (hits F d).card := by
  have ha := (pairs_lower F p).trans (Nat.mul_le_mul_left _ (pairs_upper h))
  have hb := Nat.mul_le_mul_right F.card hL
  nlinarith only [ha,hb]

/-- At least two points per label on average force a translated
double copy. Its size increases with the actual surplus of points. -/
theorem chisel (hf : F.Nonempty) (h : Stencil F p S)
    (hL : 2*(F.image p).card ≤ F.card) :
    ∃ G d, G.Nonempty ∧ d ∈ S ∧ Frame F G d ∧
      F.card ≤ 4*S.card*G.card ∧
      F.card^2 ≤ 8*(F.image p).card*S.card*G.card := by
  have H := pairs_gain h hL
  have hn := card_pos.mpr hf
  have hs : S.Nonempty := by
    by_contra! h
    simp [h,hn.ne'] at H
  obtain ⟨d,hd,hh⟩ := exists_max_image S (fun d => (hits F d).card) hs
  have ht := H.trans (Nat.mul_le_mul_left _ ((sum_le_card_nsmul S _ _ hh).trans_eq
    (by rw [smul_eq_mul])))
  have hd' : 0 < d := by
    by_contra! hz
    simp [hits,show d=0 by omega,hn.ne'] at ht
  obtain ⟨i,hi⟩ := lane_choice (hits F d) d
  let G := lane (hits F d) d i
  have ha : F.card^2 ≤ 8*(F.image p).card*S.card*G.card :=
    ht.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi)).trans_eq (by unfold G;ring))
  have hb : F.card ≤ 4*S.card*G.card := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [← pow_two]
    exact ha.trans (by
      calc
        _ = 2*(F.image p).card * (4*S.card*G.card) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hL)
  have hc : G.Nonempty := by
    by_contra! hz
    simp [hz,hn.ne'] at hb
  exact ⟨G,d,hc,hd,lane_frame (filter_subset ..) hd'
    (fun x hx => (mem_filter.mp hx).2.2) i,hb,ha⟩

end Erdos749.Basalt
