import Erdos749.PartnerRoom

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-! A uniform bound over all finite sets of target sums. The
disjointness from the old prefix is used only in the linear term. -/

variable (h : room p (a*c) (a*d) g k y z r L)

lemma fee_total (D : Set ℕ) (F : Finset ℕ) (z : ℕ) (I T : Finset ℕ) :
    (∑ x ∈ I, ∑ n ∈ T, fee D F z x n) =
      z * (∑ x ∈ I, ∑ n ∈ T, marked D x (wealth D F z) n) +
      z^2 * (∑ x ∈ I, ∑ n ∈ T, marked D x (level D F) n) := by
  simp only [fee,sum_add_distrib,Finset.mul_sum]

include h in
lemma fee_bound (hd : economy D p d) (hs : sparse D c) (hi : I ⊆ range (2*L^2))
    (hf : F ⊆ range (2*L^2)) (hh : Disjoint F I) (ht : F.card ≤ 2*r) (T : Finset ℕ)
    (hu : (∑ n ∈ T, wealth D F z n) ≤ 2*z^(k+1)*r) :
    4*a*(∑ x ∈ I, ∑ n ∈ T, fee D F z x n) ≤ L^2*z^(k+1) := by
  have ha := (marked_sum hs hi T (wealth D F z)).trans (Nat.mul_le_mul_left _ hu)
  have hb := (level_sum hd hi hf hh T).trans (Nat.mul_le_mul_right _ ht)
  rw [fee_total]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ ha)
    (Nat.mul_le_mul_left _ hb))) ?_
  rw [mul_pow 2,pow_succ (L^2)]
  nlinarith only [Nat.mul_le_mul_right (L*z^(k+1)) h.damp,
    Nat.mul_le_mul_left (L^2) h.pair]

def over (D : Set ℕ) (F : Finset ℕ) (z k x : ℕ) :=
  ∃ T : Finset ℕ, z^(k+1) ≤ ∑ n ∈ T, fee D F z x n

include h in
lemma over_bound (hd : economy D p d) (hs : sparse D c) (hi : I ⊆ range (2*L^2))
    (hf : F ⊆ range (2*L^2)) (hh : Disjoint F I) (ht : F.card ≤ 2*r)
    (hu : ∀ T, (∑ n ∈ T, wealth D F z n) ≤ 2*z^(k+1)*r) (hz : 0 < z) :
    4*a*(I.filter (over D F z k)).card ≤ L^2 := by
  let V := I.filter (over D F z k)
  have hv (x : V) : ∃ T : Finset ℕ, z^(k+1) ≤ ∑ n ∈ T, fee D F z x n :=
    (mem_filter.mp x.property).2
  choose T hT using hv
  let U := (univ : Finset V).biUnion T
  have he (x : ℕ) (hx : x ∈ V) : z^(k+1) ≤ ∑ n ∈ U, fee D F z x n := by
    refine (hT ⟨x,hx⟩).trans (sum_le_sum_of_subset ?_)
    exact fun _ hh => mem_biUnion.mpr ⟨⟨x,hx⟩,mem_univ _,hh⟩
  have hb := sum_le_sum (s := V) he
  rw [sum_const,smul_eq_mul] at hb
  apply Nat.le_of_mul_le_mul_right _ (show 0 < z^(k+1) by positivity)
  rw [mul_assoc (4*a)]
  have hi' : V ⊆ I := filter_subset _ _
  exact (Nat.mul_le_mul_left _ hb).trans
    (fee_bound h hd hs (hi'.trans hi) hf (Disjoint.mono_right hi' hh) ht U (hu U))

end Erdos749.Trap.Partner
