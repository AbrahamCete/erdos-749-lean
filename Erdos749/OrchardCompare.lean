import Erdos749.OrchardCensus

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}

lemma w_sep (h : T.w < S.w) : T.n < S.f := by
  refine T.nbound.trans_le (le_trans ?_ S.top)
  rw [mul_comm 2 c.M, mul_assoc]
  exact Nat.mul_le_mul_left _ (T.dyW.twice S.dyW h)

lemma w_le (h : T.n ≤ S.n) : T.w ≤ S.w :=
  le_of_not_gt fun hh => h.not_gt ((w_sep hh).trans_le T.fn)

lemma d_le (h : T.n ≤ S.n) : T.d ≤ S.d :=
  Nat.le_of_mul_le_mul_right (w_le h) c.jp

lemma f_le (h : T.n ≤ S.n) : T.f ≤ S.f := by
  by_contra! hh
  have hw := (w_le h).eq_or_lt
  rcases hw with he | he
  · have hg := gap S.wf (show S.w ∣ T.f by rw [← he]; exact T.wf) hh
    exact S.nf.not_ge (hg.trans (T.fn.trans h))
  · exact hh.not_ge (T.fn.trans (w_sep he).le)

lemma w_part (h : T.n ≤ S.n) : T.w ∣ S.w := T.dyW.dvd S.dyW (w_le h)

lemma merged_tip (h : T.n ≤ S.n) : T.f = S.f ∨ T.f + T.w ≤ S.f :=
  (f_le h).eq_or_lt.imp_right fun h' => gap T.wf ((w_part h).trans S.wf) h'

theorem Stage.unique (h : T.n = S.n) : T = S := by
  have hw := le_antisymm (w_le h.le) (w_le h.ge)
  have hd := le_antisymm (d_le h.le) (d_le h.ge)
  have hf := le_antisymm (f_le h.le) (f_le h.ge)
  have hu : T.u = S.u := Nat.eq_of_mul_eq_mul_left S.wp (by
    unfold f at hf; rw [hw] at hf; exact hf)
  have hv : T.v = S.v := Nat.eq_of_mul_eq_mul_left S.dy.pos (by
    unfold n t at h; rw [hf, hd] at h; exact Nat.add_left_cancel h)
  cases T; cases S
  simp_all

/-- Proximity means that the older input reaches the newer translated suffix. -/
structure Near (T S : Stage c) : Prop where
  lt : T.n < S.n
  reach : S.h < T.n

namespace Near

lemma floor (h : Near T S) : S.h ≤ T.f := by
  by_contra! hh
  have he := gap T.wf ((w_part h.lt.le).trans S.wh) hh
  exact h.reach.not_ge (T.nf.le.trans he)

lemma close (h : Near T S) : S.w ≤ 2 * T.w := by
  by_contra! hh
  have he := T.dyW.double.twice S.dyW hh
  have ha := Nat.mul_le_mul_left c.M he
  have hb : 2 * S.h ≥ c.M * S.w := by
    have := S.hj; have := S.four; have := S.top; omega
  have hc := h.reach.trans T.nbound
  nlinarith

lemma widths (h : Near T S) : T.w = S.w ∨ 2 * T.w = S.w :=
  (w_le h.lt.le).eq_or_lt.imp_right fun he => (T.dyW.twice S.dyW he).antisymm h.close

lemma heads (h : Near T S) : T.h ≤ S.h := by
  have := T.hj; have := S.hj; have := f_le h.lt.le
  rcases h.widths with he | he
  · omega
  have ht := w_sep (show T.w < S.w by have := T.wp; omega)
  have hg := gap T.wf ((w_part h.lt.le).trans S.wf) (T.fn.trans_lt ht)
  omega

lemma bottom (h : Near T S) : S.f ≤ T.h + 2 * S.w := by
  have := h.floor; have := T.hj; have := S.hj; have := w_le h.lt.le; omega

lemma tight (h : Near T S) : S.half ≤ T.w := by have := S.hw; have := h.close; omega

lemma half_f (h : Near T S) : S.half ∣ T.f := (S.dyH.dvd T.dyW h.tight).trans T.wf

lemma half_h (h : Near T S) : S.half ∣ T.h := (S.dyH.dvd T.dyW h.tight).trans T.wh

lemma front_equal (h : Near T S) (he : T.f = S.f) : T.w = S.w := by
  exact (w_le h.lt.le).eq_or_lt.resolve_right fun h' => (w_sep h').not_ge (he.ge.trans T.fn)

end Near

def Stage.label (S : Stage c) := S.u * c.J + S.v

lemma Stage.label_bound (S : Stage c) : S.label < 2 * c.M * c.J := by
  have hh := Nat.mul_le_mul_right c.J S.hi
  rw [Nat.succ_mul] at hh
  unfold label
  have := S.tiny; omega

lemma Near.labels (h : Near T S) : T.label ≠ S.label := by
  intro he
  have hu : T.u = S.u := by
    have hh := congrArg (· / c.J) he
    simpa [Stage.label, Nat.add_mul_div_right _ _ c.jp, Nat.div_eq_of_lt S.tiny,
      Nat.div_eq_of_lt T.tiny, Nat.mul_add_div c.jp, mul_comm _ c.J] using hh
  have hv : T.v = S.v := by unfold Stage.label at he; rw [hu] at he; exact Nat.add_left_cancel he
  rcases h.widths with hw | hw
  · have hd : T.d = S.d := Nat.eq_of_mul_eq_mul_right c.jp hw
    exact h.lt.ne (by unfold Stage.n Stage.f Stage.t; rw [hu, hv, hw, hd])
  · have hh : 2 * T.f = S.f := by unfold Stage.f; rw [hu, ← mul_assoc, hw]
    have := S.hj; have := S.four; have := h.floor; have := S.wp; omega

end Erdos749.Orchard
