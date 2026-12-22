import Erdos749.HearthCost

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
/-! Expensive cells need not be paid for. Remove all candidates
whose free fan would hit a full cell *before* applying the average.
The saving is a whole factor of the number of placements. -/

def Full (W F : Finset ℕ) (R : Set ℕ) (d : ℕ) :=
  W.filter fun u => d ≤ score F R u

lemma full_charge (W F : Finset ℕ) (R : Set ℕ) (d : ℕ) (hz : 1 ≤ z) :
    (Full W F R d).card * z^d ≤ pot W z F R := by
  calc
    _ = ∑ _u ∈ Full W F R d, z^d := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ u ∈ Full W F R d, z^score F R u := sum_le_sum fun _ hu =>
      Nat.pow_le_pow_right hz (mem_filter.mp hu).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

lemma safe_step (ht : t ∈ R) (hz : 1 ≤ z) (hV : ∀ x ∈ V, x ≤ t)
    (hF : F.card+1 ≤ K) (hr : 32*z*K^2 ≤ V.card) (hu : 128*K*U ≤ V.card*z^d)
    (hc : ∀ u ∈ W, score F R u ≤ d) (hp : pot W z F R ≤ 32*U) :
    ∃ x ∈ V, (∀ u ∈ W, score (plant F t x) (R \ {t}) u ≤ d) ∧
      4*K * pot W z (plant F t x) (R \ {t}) ≤ (4*K+1) * pot W z F R := by
  let B := Full W F R d
  let J := B.biUnion fun u => V.filter fun x => contact F t x u
  have hb : B.card*z^d ≤ 32*U := (full_charge W F R d hz).trans hp
  have hj : J.card ≤ B.card*(2*K) := by
    unfold J
    apply card_biUnion_le.trans
    have hh := sum_le_sum (s:=B) (fun u _ =>
      (traffic hV F u).trans (Nat.mul_le_mul_left 2 hF))
    simpa [sum_const,smul_eq_mul] using hh
  have hj' : 2*J.card ≤ V.card := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < z^d)
    apply le_trans _ hu
    calc
      _ ≤ 2*(B.card*(2*K))*z^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj)
      _ = 4*K*(B.card*z^d) := by ring
      _ ≤ _ := by apply (Nat.mul_le_mul_left _ hb).trans; exact le_of_eq (by ring)
  have he : 16*z*K^2 ≤ (V \ J).card := by
    have := card_sdiff_add_card_inter V J
    have := card_le_card (inter_subset_right (s₁:=V) (s₂:=J))
    rw [show 32*z*K^2 = 2*(16*z*K^2) by ring] at hr
    omega
  obtain ⟨x,hx,hd,hm⟩ := cheap ht hz (fun _ hx => hV _ (mem_sdiff.mp hx).1) hF he W
  obtain ⟨hx,hj⟩ := mem_sdiff.mp hx
  refine ⟨x,hx,?_,hm⟩
  intro u hu
  apply (debit ht (hV x hx) hd u).trans
  split
  · next h =>
      have hn : ¬d ≤ score F R u := fun hs =>
        hj (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,hs⟩,mem_filter.mpr ⟨hx,h⟩⟩)
      omega
  · exact hc u hu

end Erdos749.Hearth
