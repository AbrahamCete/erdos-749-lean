import Erdos749.CoupledDiagonal

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

open AdditiveCombinatorics

variable (P : Plan) {k n N : ℕ} {w : P.s.Table} {d : P.Assignment}

lemma swap_mem {u : P.s.Link k k} (h : u ∈ P.group w d k k n) :
    u.swap ∈ P.group w d k k n :=
  P.group_points (mem_filter.mp h).2.2.1 (mem_filter.mp h).2.1
    ((Nat.add_comm _ _).trans (mem_filter.mp h).2.2.2)

theorem ordered_cap (w d n) : sumRep (P.seq w d) n ≤ 2*P.s.g := by
  rw [sumRep_eq]
  rcases (fibers (P.seq w d) n).eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  obtain ⟨k,hk,l,hl,a,ha,_⟩ := P.sorted hp
  rcases lt_or_eq_of_le hl with h|rfl
  · let S := (P.group w d k l n).image (P.s.value w)
    have hh : fibers (P.seq w d) n ⊆ S ∪ S.image Prod.swap := by
      intro q hq
      obtain ⟨b,hb,rfl|rfl⟩ := P.all_sorted hl ha hq
      · exact mem_union_left _ (mem_image_of_mem _ hb)
      · exact mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ hb))
    have he : S.card ≤ P.s.g := card_image_le.trans (P.unequal_cap h)
    rw [two_mul]
    exact (card_le_card hh).trans ((card_union_le _ _).trans
      (Nat.add_le_add he (card_image_le.trans he)))
  · have hh : fibers (P.seq w d) n ⊆ (P.group w d l l n).image (P.s.value w) := by
      intro q hq
      obtain ⟨b,hb,rfl|rfl⟩ := P.all_sorted le_rfl ha hq
      · exact mem_image_of_mem _ hb
      · exact mem_image.mpr ⟨b.swap,P.swap_mem hb,rfl⟩
    have ht : 2 ≤ l := by have := P.start_ge; omega
    exact (card_le_card hh).trans (card_image_le.trans
      ((P.equal_cap ht).trans (Nat.mul_le_mul_left 2 P.s.mult)))

lemma box_lower (hk : P.start ≤ k)
    (h : (P.eraseList w d k).card < P.keep k ∧ (P.damaged w k).card < P.auxKeep k)
    (hn : P.base k ≤ N) : P.keep k ≤ (box (P.seq w d) N).card := by
  apply (P.saved_many hk h).trans
  apply card_le_card_of_injOn (P.s.code w)
  · intro p hp
    exact mem_box.mpr ⟨(P.s.code_lt _ _).trans_le hn,k,hk,p,hp,rfl⟩
  · intro p hp q hq he
    exact P.s.code_inj (P.from_stock hp).1 (P.from_stock hq).1 he

theorem finite_set (N : ℕ) : ∃ A : Set ℕ, (∀ n, sumRep A n ≤ 2*P.s.g) ∧
    ∀ k ≥ P.start, k ≤ N → P.keep k ≤ (box A (P.base k)).card := by
  obtain ⟨w,d,h⟩ := P.finite_choice N
  exact ⟨P.seq w d,P.ordered_cap w d,fun _ hk hn => P.box_lower hk (h _ hk hn) le_rfl⟩

end Erdos749.Coupled.Plan
