import Erdos749.LagoonRange

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

open Reef
open Trellis (Sized)

def tickets (N R : ℕ) (X U : Finset ℕ) :=
  (range ((2*R*R)/N+1)).image (view N X U)

lemma member {X U : Finset ℕ} (ht : t < 2*R*R) :
    view N X U (t/N) ∈ tickets N R X U := mem_image.mpr
  ⟨_,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht.le)),rfl⟩

namespace Flight
variable {X U : Finset ℕ} (h : Flight m N R v w d j X U)
include h

lemma tickets_small : (tickets N R X U).card ≤ 2^(5*m) := by
  apply card_image_le.trans
  rw [card_range]
  have hr : R ≤ N := by
    conv_rhs => rw [h.width]
    exact Nat.le_mul_of_pos_right _ h.rv.2
  have hh : 2*R*R ≤ 2*N*N := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hr
  have he : 2*R*R/N ≤ 2*N := Nat.div_le_of_le_mul (hh.trans_eq (mul_comm ..))
  have hw : 4*N ≤ 2^(5*m) := by
    have := h.large
    apply (Nat.mul_le_mul_left 4 h.ceil).trans
    rw [←pow_succ',show (4:ℕ) = 2^2 from rfl,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := h.pos
  omega

lemma tickets_near (hn : R ≤ v * 2^(m/16)) :
    (tickets N R X U).card ≤ 2^(m/14-1) := by
  apply card_image_le.trans
  rw [card_range]
  have hh : 2*R*R ≤ 2*2^(m/16)*N := (Nat.mul_le_mul_left (2*R) hn).trans_eq
    (by rw [h.width];ring)
  have he : 2*R*R/N ≤ 2*2^(m/16) := Nat.div_le_of_le_mul (hh.trans_eq (mul_comm ..))
  have hw : 4*2^(m/16) ≤ 2^(m/14-1) := by
    have := h.large
    rw [show (4:ℕ) = 2^2 from rfl,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw' : 0 < 2^(m/16) := by positivity
  omega

lemma menu {A : Finset (Finset (ZMod N))} (ha : A.card ≤ 2^(m/14-1))
    (hs : ∀ s ∈ A, s.card ≤ 2^(m+m/5000)) :
    ∃ G H : Finset (Finset (ZMod N)), Sized m G H ∧ A ∪ tickets N R X U ⊆ G ∪ H := by
  by_cases hn : R ≤ v * 2^(m/16)
  · refine ⟨A ∪ tickets N R X U,∅,⟨?_,by simp,?_,by simp⟩,subset_union_left⟩
    · have := h.large
      exact (card_union_le ..).trans ((Nat.add_le_add ha (h.tickets_near hn)).trans_eq (by
        rw [← two_mul,← pow_succ',Nat.sub_add_cancel (by omega)]))
    intro s he
    rcases mem_union.mp he with he|he
    · exact hs s he
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    have := h.premium
    exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^d)).trans ((h.size t).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨A,tickets N R X U,⟨ha.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    h.tickets_small,hs,?_⟩,Subset.rfl⟩
  intro s he
  obtain ⟨t,_,rfl⟩ := mem_image.mp he
  exact h.far_size hn t

end Flight

end Erdos749.Lagoon
