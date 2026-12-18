import Erdos749.PartnerTax

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-! The two potential tests and the exclusions together leave
at least one permissible new element. -/

variable {W : Finset (Set ℕ)}

def occupied (W : Finset (Set ℕ)) (L : ℕ) :=
  W.biUnion fun D => box D (2*L^2)

def candidates (W : Finset (Set ℕ)) (F : Finset ℕ) (L : ℕ) :=
  Finset.Ico (L^2) (2*L^2) \ (F ∪ occupied W L)

lemma large (h : room p (W.card*c) (W.card*d) g k y z r L)
    (hs : ∀ D ∈ W, sparse D c) (ht : F.card ≤ 2*r) :
    3*L^2 ≤ 4*(candidates W F L).card := by
  have ha := card_sdiff_add_card_inter (Finset.Ico (L^2) (2*L^2)) (F ∪ occupied W L)
  have he : (occupied W L).card ≤ W.card*c*L := by
    refine card_biUnion_le.trans ((sum_le_sum (fun D hD => (hs D hD).head L)).trans ?_)
    rw [sum_const,smul_eq_mul,mul_assoc]
  have hh := (card_le_card (inter_subset_right
    (s₁ := Finset.Ico (L^2) (2*L^2)) (s₂ := F ∪ occupied W L))).trans
      ((card_union_le _ _).trans (Nat.add_le_add ht he))
  rw [Nat.card_Ico] at ha
  have := h.space
  unfold candidates
  omega

lemma many_bound (W : Finset (Set ℕ)) (f : Set ℕ → Finset ℕ)
    (hh : ∀ D ∈ W, 4*W.card*(f D).card ≤ L^2) : 4*(W.biUnion f).card ≤ L^2 := by
  rcases W.eq_empty_or_nonempty with h|h
  · simp [h]
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr h)
  rw [← mul_assoc,mul_comm W.card]
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [Finset.mul_sum]
  exact (sum_le_sum hh).trans_eq (by rw [sum_const,smul_eq_mul])

lemma choose (h : room p (W.card*c) (W.card*d) g k y z r L)
    (hd : ∀ D ∈ W, economy D p d) (hs : ∀ D ∈ W, sparse D c)
    (hr : 0 < r) (hz : 0 < z)
    (hf : F ⊆ range (2*L^2)) (ht : F.card ≤ 2*r)
    (hw : ∀ D ∈ W, ∀ T, (∑ n ∈ T, wealth D F z n) ≤ 2*z^(k+1)*r)
    (hu : (∑ n ∈ band L, power F y n) ≤ 4*L^2) :
    ∃ x : ℕ, L^2 ≤ x ∧ x < 2*L^2 ∧ (∀ D ∈ W, x ∉ D) ∧ x ∉ F ∧
      ¬costly F y r L x ∧ ∀ D ∈ W, ∀ T, (∑ n ∈ T, fee D F z x n) < z^(k+1) := by
  let I := candidates W F L
  have hi : I ⊆ range (2*L^2) := fun _ hx =>
    mem_range.mpr (mem_Ico.mp (mem_sdiff.mp hx).1).2
  have hh : Disjoint F I :=
    disjoint_left.mpr fun _ hl hs => (mem_sdiff.mp hs).2 (mem_union_left _ hl)
  have he := costly_bound ht hr hu I
  let V := W.biUnion fun D => I.filter (over D F z k)
  have hb : 4*V.card ≤ L^2 := many_bound _ _ fun D hD =>
    over_bound h (hd D hD) (hs D hD) hi hf hh ht (hw D hD) hz
  have hv := large h hs ht
  change _ ≤ 4*I.card at hv
  have hl : 0 < L^2 := pow_pos h.size _
  let U := I.filter (costly F y r L) ∪ V
  have hU : U.card < I.card := by
    have := card_union_le (I.filter (costly F y r L)) V
    unfold U
    omega
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hU
  obtain ⟨ht',hf⟩ := mem_sdiff.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht'
  refine ⟨x,h₁,h₂,fun D hD h => hf
    (mem_union_right _ (mem_biUnion.mpr ⟨D,hD,mem_box.mpr ⟨h₂,h⟩⟩)),
    fun h => hf (mem_union_left _ h),
    fun h => hx' (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)),?_⟩
  exact fun D hD T => lt_of_not_ge fun h => hx'
    (mem_union_right _ (mem_biUnion.mpr ⟨D,hD,mem_filter.mpr ⟨hx,T,h⟩⟩))

end Erdos749.Trap.Partner
