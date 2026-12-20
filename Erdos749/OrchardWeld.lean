import Erdos749.OrchardCompare

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}

/-- Exactly those completed nodes of the upper tree that did not occur
in the lower tree despite being contained in the lower full prefix. -/
def welds (T S : Stage c) :=
  S.tree.filter fun l => l.stop ≤ T.f ∧ ¬ Done T l

lemma in_welds : l ∈ welds T S ↔ Done S l ∧ l.stop ≤ T.f ∧ ¬ Done T l := by
  rw [welds, mem_filter, in_tree]

lemma Near.old_half (h : Near T S) (hl : Binary l) (hv : l.stop ≤ T.f)
    (hb : l.b ≤ S.half) : Done T l := by
  refine ⟨hl, hv, or_iff_not_imp_left.mpr fun h' => ?_⟩
  have ha : stamp l ≤ (2 * c.M + 1) * S.half := by
    unfold stamp
    nlinarith [Nat.mul_le_mul_left c.M hb]
  have hm : c.M * (2 * c.M + 1) ≤ 4 * (c.M - 1) * (c.M - 1) := by
    generalize hg : c.M - 1 = k
    have hh : c.M = k + 1 := by have := c.m4; omega
    rw [hh]
    have hk : 3 ≤ k := by have := c.m4; omega
    nlinarith [Nat.mul_le_mul_right (2 * k + 1) hk]
  have he : (c.M - 1) * S.w ≤ T.f := by
    have h' := Nat.mul_le_mul_right S.w (Nat.sub_add_cancel (show 1 ≤ c.M from c.mp)).le
    rw [add_mul, one_mul] at h'
    have := S.hj; have := S.top; have := h.floor; omega
  unfold Paid
  calc
    _ ≤ _ := Nat.mul_le_mul_left c.M ha
    _ = c.M * (2 * c.M + 1) * S.half := (mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hm
    _ = 2 * (c.M - 1) * ((c.M - 1) * S.w) := by rw [← S.hw]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

lemma Near.weld_big (h : Near T S) (hl : l ∈ welds T S) : S.w ≤ l.b := by
  obtain ⟨hh, hv, hn⟩ := in_welds.mp hl
  have h' : S.half < l.b := lt_of_not_ge fun hb => hn (h.old_half hh.bin hv hb)
  rw [← S.hw]
  exact S.dyH.twice hh.bin.power h'

lemma Near.weld_dvd (h : Near T S) (hl : l ∈ welds T S) : S.w ∣ stamp l := by
  have hb := (in_welds.mp hl).1.bin
  exact (S.dyW.dvd hb.power (h.weld_big hl)).trans hb.stamp_dvd

lemma Near.paid_early (h : Near T S) (hl : Binary l) (hb : S.w ≤ l.b) (hp : Paid S l) :
    l.stop ≤ T.h := by
  have hv : l.stop < S.h := by have := hp.early; have := S.hj; have := S.wp; omega
  have hh := gap ((S.dyW.dvd hl.power hb).trans hl.tip) S.wh hv
  have := h.bottom; have := S.hj; omega

lemma Near.weld_early (h : Near T S) (hl : l ∈ welds T S) : l.stop ≤ T.h := by
  obtain ⟨hh, hv, hn⟩ := in_welds.mp hl
  exact h.paid_early hh.bin (h.weld_big hl) (hh.new hv hn).2

lemma Near.weld_span (h : Near T S) (hl : l ∈ welds T S) (hu : u ∈ welds T S) :
    stamp u < stamp l + 2 * S.w := by
  obtain ⟨hh, hv, hn⟩ := in_welds.mp hl
  obtain ⟨hh', hv', hn'⟩ := in_welds.mp hu
  have hf : S.f ≤ T.f + S.w := by have := h.floor; have := S.hj; omega
  have he := (hh.new hv hn).1
  have he' := (hh'.new hv' hn').2
  unfold Paid at he'
  apply Nat.lt_of_mul_lt_mul_left (a := c.M)
  nlinarith [Nat.mul_le_mul_left (2 * (c.M - 1)) hf,
    Nat.mul_le_mul_right S.w (Nat.sub_le c.M 1)]

theorem Near.weld_count (h : Near T S) : (welds T S).card ≤ 2 := by
  let W := (welds T S).image stamp
  have he : W.card = (welds T S).card := card_image_iff.mpr fun _ hl _ hu hh =>
    (in_welds.mp hl).1.bin.stamp_inj (in_welds.mp hu).1.bin hh
  rw [← he]
  rcases W.eq_empty_or_nonempty with hw | hw
  · simp [hw]
  obtain ⟨v, hv, hmin⟩ := W.exists_min_image id hw
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
  have hs : W ⊆ {stamp l, stamp l + S.w} := by
    intro w hw
    have h' : stamp l ≤ w := hmin w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    simp only [mem_insert, mem_singleton]
    rcases h'.eq_or_lt with he | he
    · exact .inl he.symm
    right
    have hg := gap (h.weld_dvd hl) (h.weld_dvd hu) he
    exact (hg.eq_or_lt.resolve_right fun he' => (h.weld_span hl hu).not_ge (by
      have hh := gap (dvd_add (h.weld_dvd hl) dvd_rfl) (h.weld_dvd hu) he'
      omega)).symm
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

end Erdos749.Orchard
