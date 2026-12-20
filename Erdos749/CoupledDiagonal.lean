import Erdos749.CoupledUnequal

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

/-! On the diagonal of equal lengths, count both prime orders in
each coordinate, but do not double the resulting four a second time. -/

variable (P : Plan) {k l n : ℕ} {w : P.s.Table} {d : P.Assignment}

lemma joint_unique {u v : P.s.Link k l} (hu : u ∈ P.group w d k l n)
    (hv : v ∈ P.group w d k l n) (he : P.s.raw u = P.s.raw v)
    (ha : P.aux w d u = P.aux w d v) : u = v := by
  obtain ⟨hp,hq⟩ := Prod.mk.inj he
  have hh := P.pair_eq hu
  rw [hp,hq,ha] at hh
  exact hh.symm.trans (P.pair_eq hv)

lemma aux_orders (hk : 2 ≤ k) (p : ℕ × ℕ) :
    ((P.group w d k k n).filter fun u => P.s.raw u = p).card ≤ 2 := by
  let S := (P.group w d k k n).filter fun u => P.s.raw u = p
  rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [show (P.group w d k k n).filter (fun u => P.s.raw u = p) = ∅ from h]; simp
  apply le_trans _ (card_le_two (a := P.aux w d a) (b := ((P.aux w d a).2,(P.aux w d a).1)))
  apply card_le_card_of_injOn (P.aux w d)
  · intro b hb
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    obtain ⟨hb,hq⟩ := mem_filter.mp hb
    have hh := (P.decode_aux le_rfl hb ha (hq.trans hp.symm)).1
    have he := P.u.inactive_pair (P.u.diagonal hk) (P.raw_mem (P.aux_mem hb))
      (P.raw_mem (P.aux_mem ha)) (P.raw_low hh)
    simpa only [mem_coe,mem_insert,mem_singleton,Scheme.raw,rawPair,Prod.mk.eta] using he
  · intro a ha b hb he
    exact P.joint_unique (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

theorem equal_cap (hk : 2 ≤ k) : (P.group w d k k n).card ≤ 4 := by
  let S := P.group w d k k n
  have hf : ∀ u ∈ S, P.s.raw u ∈ S.image P.s.raw := fun _ h => mem_image_of_mem _ h
  apply le_trans (card_le_mul_card_image_of_maps_to hf 2 (fun p _ => P.aux_orders hk p))
  exact Nat.mul_le_mul_left _ (P.raw_orders le_rfl (P.s.diagonal hk))

open AdditiveCombinatorics

def seq (w : P.s.Table) (d : P.Assignment) : Set ℕ :=
  {a | ∃ k ≥ P.start, ∃ p ∈ P.saved w d k, a = P.s.code w p}

lemma group_points {a : P.s.Point k} {b : P.s.Point l} (ha : a ∈ P.saved w d k)
    (hb : b ∈ P.saved w d l) (he : P.s.code w a + P.s.code w b = n) :
    (a,b) ∈ P.group w d k l n :=
  mem_filter.mpr ⟨mem_product.mpr ⟨(P.from_stock ha).1,(P.from_stock hb).1⟩,ha,hb,he⟩

lemma sorted {p : Pair} (hp : p ∈ fibers (P.seq w d) n) :
    ∃ k ≥ P.start, ∃ l ≤ k, ∃ a ∈ P.group w d k l n,
      p = P.s.value w a ∨ p = (P.s.value w a).swap := by
  obtain ⟨he,⟨k,hk,a,ha,ha'⟩,l,hl,b,hb,hb'⟩ := mem_fibers.mp hp
  rw [ha',hb'] at he
  rcases le_total l k with h|h
  · exact ⟨k,hk,l,h,_,P.group_points ha hb he,Or.inl (Prod.ext ha' hb')⟩
  · exact ⟨l,hl,k,h,_,P.group_points hb ha ((Nat.add_comm _ _).trans he),
      Or.inr (Prod.ext ha' hb')⟩

lemma all_sorted {a : P.s.Link k l} (hl : l ≤ k) (ha : a ∈ P.group w d k l n)
    {p : Pair} (hp : p ∈ fibers (P.seq w d) n) :
    ∃ b ∈ P.group w d k l n, p = P.s.value w b ∨ p = (P.s.value w b).swap := by
  obtain ⟨K,_,L,hL,b,hb,he⟩ := P.sorted hp
  have hh := (mem_filter.mp ha).2.2.2.trans (mem_filter.mp hb).2.2.2.symm
  obtain ⟨rfl,rfl⟩ := P.s.lengths hl hL (a := a.1) (b := a.2) (c := b.1) (d := b.2)
    (w := w) hh
  exact ⟨b,hb,he⟩

end Erdos749.Coupled.Plan
