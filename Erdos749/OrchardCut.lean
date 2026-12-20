import Erdos749.OrchardWeld

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}

lemma Near.strict_floor (h : Near T S) (hw : T.w < S.w) : S.f ≤ c.M * S.w := by
  have he : T.n < c.M * S.w := T.nbound.trans_le (by
    rw [mul_comm 2 c.M, mul_assoc]
    exact Nat.mul_le_mul_left c.M (T.dyW.twice S.dyW hw))
  by_contra! hh
  have hv := gap (dvd_mul_left _ _) S.wf hh
  have := h.reach; have := S.hj; omega

lemma Near.split (h : Near T S) (hu : Done S u) (hv : u.stop > T.h) :
    u.b ≤ T.w := by
  by_contra! hh
  have hb : S.w ≤ u.b := h.close.trans (T.dyW.twice hu.bin.power hh)
  rcases hu.bill with h' | h'
  · have he := h'.trans_le hu.last
    rcases (w_le h.lt.le).eq_or_lt with he' | he'
    · have h'' := hu.thick (he' ▸ hh)
      have := h.bottom; omega
    exact he.not_ge ((h.strict_floor he').trans (Nat.mul_le_mul_left _ hb))
  exact hv.not_ge (h.paid_early hu.bin hb h')

lemma Near.across (h : Near T S) (hu : Done S u) (hi : T.h ≤ i) (hi' : T.w ∣ i) :
    u.stop ≤ i ∨ i ≤ u.a := by
  rcases le_or_gt u.stop T.h with he | he
  · exact .inl (he.trans hi)
  rcases le_or_gt i u.a with ha | ha
  · exact .inr ha
  exact .inl (hu.bin.no_cross
    ((hu.bin.power.dvd T.dyW (h.split hu he)).trans hi') ha)

lemma Near.cuts_old (h : Near T S) (hu : Done S u) :
    u.stop ≤ T.h ∨ T.h ≤ u.a := h.across hu le_rfl T.wh

lemma Near.cuts_partial (h : Near T S) (hu : Done S u) :
    u.stop ≤ T.f ∨ T.f ≤ u.a := h.across hu T.hlt.le T.wf

lemma inside_front (h : T.n ≤ S.n) (hl : l ∈ T.front) :
    ∃ u ∈ S.front, l.Inside u :=
  top_of_done ((in_front.mp hl).1.mono (f_le h))

def Stage.full (S : Stage c) : Leaf := ⟨S.f, S.w⟩

lemma fill (h : T.n ≤ S.n) (hf : T.f < S.f) : Done S T.full := by
  have h' : Binary T.full := ⟨T.dyW, T.wf⟩
  have he : T.full.stop ≤ S.f := (merged_tip h).resolve_left hf.ne
  rcases (w_le h).eq_or_lt with ht | ht
  · exact ⟨h', he, .inl (T.top.trans_lt (Nat.lt_add_of_pos_right T.wp))⟩
  · exact small_done h' he (show T.w ≤ S.half from by
      have := T.dyW.twice S.dyW ht; have := S.hw; omega)

lemma fill_front (h : Near T S) (hf : T.f < S.f) : T.full ∈ S.front := by
  have hh := fill h.lt.le hf
  apply in_front.mpr
  refine ⟨hh, fun u hu huv => ?_⟩
  have ha : T.h < u.stop := T.hlt.trans_le ((Nat.le_add_right _ T.w).trans huv.2)
  exact by_contra fun he => (h.split hu ha).not_gt (huv.strict he)

lemma Stage.tip_fills (S : Stage c) : S.tip.Inside S.full :=
  ⟨le_rfl, (Nat.add_le_add_left S.below.le _)⟩

lemma Near.full_before (h : Near T S) (hl : l ∈ T.front) (hu : u ∈ S.front)
    (hi : l.Hit i) (hj : u.Hit i) : l.Inside u := by
  obtain ⟨v, hv, hlv⟩ := inside_front h.lt.le hl
  have := S.front_apart hv hu (hlv.hit hi) hj
  exact this ▸ hlv

lemma Near.frozen (h : Near T S) (hu : u ∈ S.front) (he : u.stop ≤ T.f)
    (hw : u ∉ welds T S) : u ∈ T.front := by
  have hh := (in_front.mp hu).1
  have ht : Done T u := by_contra fun hn => hw (in_welds.mpr ⟨hh, he, hn⟩)
  exact in_front.mpr ⟨ht, fun v hv hi => (in_front.mp hu).2 _ (hv.mono (f_le h.lt.le)) hi⟩

lemma Near.older (h : Near T S) (hu : u ∈ S.front) (he : u.stop ≤ T.f)
    (hi : u.Hit i) : ∃ l ∈ T.front, l.Inside u ∧ l.Hit i := by
  obtain ⟨l, hl, hv⟩ := front_cover (hi.2.trans_le he)
  exact ⟨l, hl, h.full_before hl hu hv hi, hv⟩

end Erdos749.Orchard
