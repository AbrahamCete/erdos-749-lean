import Erdos749.CoralSelf

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Pattern

namespace Rig

variable {p : Pattern d n} {q : Pace} (g : Rig p q)

/-- A correspondence whose two projected words recover one another with
a bounded number of ambient parameters. No restriction on fibre sizes
at intermediate cut levels is assumed. -/
structure Link (q : Pace) (f : Bool → S → S) (X : Set S) (d : ℕ) where
  ctx : Finset S
  room : ctx.card ≤ 4*d
  read : ∀ x ∈ X, ∀ b, ∀ L : Subfield S,
    (∀ a ∈ ctx, a ∈ L) → q.clear L (f b x) →
    x ∈ L ∧ ∀ t, q.clear L (f t x)

theorem parallel (X : Set S) (f : Bool → S → S) (link : Link q f X d)
    (H : ∀ x ∈ X, ∀ b, g.ok b (f b x)) : X.Countable := by
  by_contra hx
  have hm (b : Bool) (x : S) (ha : x ∈ X) :
      f b x ≠ 0 ∧ f b x ∈ q.field d := ⟨(H x ha b).1,(H x ha b).2.1⟩
  obtain ⟨Y,hy,hy',⟨a⟩⟩ := p.restrict q _ hx (hm false)
  obtain ⟨Z,hz,hz',⟨u⟩⟩ := p.restrict q (f true) hy' (fun x ha => hm _ _ (hy ha))
  obtain ⟨v⟩ := a.shrink hz
  let A (b : Bool) : Cut p q (f b) Z := Bool.rec v u b
  let l (b : Bool) := (A b).l
  let offer (a : p.Row) (x : S) : Finset S :=
    if l a.1 ≤ a.2.1.val then {p.view q (a.2.1.val+1) (f a.1 x)} else ∅
  obtain ⟨b,hb⟩ : ∃ b, 2 * p.depth (l b) ≤ p.depth (l true) + p.depth (l false) := by
    rcases le_total (p.depth (l true)) (p.depth (l false)) with h|h
    · exact ⟨true,by omega⟩
    · exact ⟨false,by omega⟩
  let ctx := link.ctx ∪ q.orbitals d (A b).tag
  let raw (x : S) := q.orbitals (p.back (l b)).natDegree (f b x)
  apply hz'
  refine q.focus p.pos g.generic g.b Z offer (p.charge l) ?_ ?_ ?_ ctx raw ?_ ?_
    (N := rounds d) ?_ ?_
  · intro j x _
    unfold offer charge; split <;> simp
  · intro j x hx z h
    unfold offer at h
    split at h
    · rw [mem_singleton.mp h]; exact (H x (hy (hz hx)) j.1).2.2 _ _
    · simp at h
  · intro j x _
    by_cases h : l j.1 ≤ j.2.1.val
    · refine ((A j.1).thin j.2.1 h (p.view q (j.2.1.val+1) (f j.1 x))).mono ?_
      rintro y ⟨hy,he⟩
      simp only [offer,ite_eq_left h,disjoint_singleton_left,mem_singleton,not_not] at he
      exact ⟨hy,he.symm⟩
    · simp [offer,h]
  · intro x _
    rw [charge_sum]
    exact (q.orbital_size ..).trans ((p.height (l b)).trans_le hb)
  · intro x hx L hC hr
    have hg := q.clear_of p.pos (A b).tag_mem (L := L)
      (fun z hz => hC z (mem_union_right _ hz))
    have ht := q.resume (p.monic (l b)) (hm b _ (hy (hz hx))).1
      (show q.clear L (p.view q (l b) (f b x)) by rw [(A b).fixed x hx]; exact hg) hr
    have hh := link.read x (hy (hz hx)) b L (fun z hz => hC _ (mem_union_left _ hz)) ht
    refine ⟨hh.1, ?_⟩
    intro j z he
    unfold offer at he
    split at he
    · rw [mem_singleton.mp he]
      exact (q.action_clear _ (hh.2 j.1)).seen
    · simp at he
  · have hh : ctx.card ≤ 4*d+d := (card_union_le ..).trans
      (Nat.add_le_add link.room (q.orbital_size ..))
    rw [p.rows]; unfold rounds; omega
  · intro a
    unfold charge limit; split <;> simp; omega

end Rig

end Erdos749.Coral
