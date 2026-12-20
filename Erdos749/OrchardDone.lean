import Erdos749.OrchardStage
import Mathlib.Tactic.Linarith

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}

/-- A late leaf finishes directly; earlier leaves wait for their own odd
threshold. This imposes just one scalar test on each tree node. -/
def Paid (S : Stage c) (l : Leaf) := c.M * stamp l ≤ 2 * (c.M - 1) * S.f

structure Done (S : Stage c) (l : Leaf) : Prop where
  bin : Binary l
  last : l.stop ≤ S.f
  bill : c.M * l.b < l.stop ∨ Paid S l

lemma Paid.early (h : Paid S l) : 2 * l.stop + l.b + 2 * S.w ≤ 2 * S.f := by
  apply Nat.le_of_mul_le_mul_left _ c.mp
  unfold Paid stamp at h
  have he : c.M - 1 + 1 = c.M := Nat.sub_add_cancel c.mp
  have hh := Nat.mul_le_mul_right S.f he.le
  have hv := Nat.mul_le_mul_right S.f he.ge
  nlinarith [S.top]

lemma Done.down (h : Done S u) (hl : Binary l) (hv : l.Inside u) : Done S l := by
  refine ⟨hl, hv.2.trans h.last, ?_⟩
  rcases h.bill with hh | hh
  · have hb := gap (dvd_mul_left _ _) h.bin.tip hh
    have hu : c.M * u.b ≤ u.a := by unfold Leaf.stop at hb; omega
    exact .inl (((Nat.mul_le_mul_left c.M hv.length).trans hu).trans_lt
      (hv.1.trans_lt (Nat.lt_add_of_pos_right hl.pos)))
  · have he : stamp l ≤ stamp u := Nat.add_le_add (Nat.mul_le_mul_left 2 hv.2) hv.length
    exact .inr ((Nat.mul_le_mul_left _ he).trans hh)

theorem small_done (hl : Binary l) (hv : l.stop ≤ S.f) (hb : l.b ≤ S.half) :
    Done S l := by
  refine ⟨hl, hv, or_iff_not_imp_left.mpr fun h => ?_⟩
  have ha : stamp l ≤ (2 * c.M + 1) * S.half := by
    unfold stamp
    have he := Nat.mul_le_mul_left c.M hb
    nlinarith
  have hm : 2 * c.M + 1 ≤ 4 * (c.M - 1) := by have := c.m4; omega
  unfold Paid
  calc
    _ ≤ c.M * (4 * (c.M - 1) * S.half) :=
      Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul_right _ hm))
    _ = 2 * (c.M - 1) * (c.M * S.w) := by rw [← S.hw]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ S.top

lemma Done.mono (h : Done T l) (ht : T.f ≤ S.f) : Done S l := by
  refine ⟨h.bin, h.last.trans ht, ?_⟩
  exact h.bill.imp_right fun h => le_trans h (Nat.mul_le_mul_left _ ht)

lemma Done.thick (h : Done S l) (hb : S.w < l.b) : l.stop + 2 * S.w ≤ S.f := by
  have hh := S.dyW.twice h.bin.power hb
  have hp := h.bill.resolve_left (by
    intro ht
    have he := Nat.mul_le_mul_left c.M hh
    have hf := S.upper
    have hw := S.wp
    nlinarith [h.last])
  have := hp.early
  omega

lemma Done.boundary (h : Done S l) : l.stop ≤ S.h ∨ S.h ≤ l.a := by
  rcases lt_or_ge S.w l.b with ht | ht
  · left; have := h.thick ht; have := S.hj; omega
  exact (le_or_gt S.h l.a).symm.imp_left fun he =>
    h.bin.no_cross ((h.bin.power.dvd S.dyW ht).trans S.wh) he

lemma Done.new (h : Done S l) (ht : l.stop ≤ T.f) (he : ¬ Done T l) :
    2 * (c.M - 1) * T.f < c.M * stamp l ∧ Paid S l := by
  have hh : ¬ (c.M * l.b < l.stop ∨ Paid T l) := fun hh => he ⟨h.bin, ht, hh⟩
  exact ⟨lt_of_not_ge (fun hv => hh (.inr hv)), h.bill.resolve_left (fun hv => hh (.inl hv))⟩

end Erdos749.Orchard
