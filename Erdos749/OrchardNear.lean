import Erdos749.OrchardSelf

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}
variable {τ σ : Tape p → Tape p}
variable {V : Finset (Tape p)}

lemma Near.tip (h : Near T S) :
    ∃ r : ℕ, r ≤ c.J ∧ T.t < T.d * r ∧ Leaf.mk T.f (T.d * r) ∈ S.leaves := by
  rcases (f_le h.lt.le).eq_or_lt with he | he
  · have hd : T.d = S.d := Nat.eq_of_mul_eq_mul_right c.jp (h.front_equal he)
    have hh := h.lt
    unfold Stage.n Stage.t at hh
    rw [he, hd] at hh
    refine ⟨S.v, S.tiny.le, ?_, ?_⟩
    · rw [Stage.t, hd]; omega
    · rw [he, hd]; exact in_leaves.mpr (.inl rfl)
  exact ⟨c.J, le_rfl, T.below, in_leaves.mpr (.inr (fill_front h he))⟩

lemma Stage.take_tip (hx : x ∈ words p T.n) (hr : T.t ≤ b) :
    (Leaf.mk T.f b).take x = T.tip.take x := by
  ext i
  by_cases hi : i < T.t
  · exact (Leaf.take_at _ _ (hi.trans_le hr)).trans (Leaf.take_at T.tip x hi).symm
  have he : T.n ≤ T.f + i := Nat.add_le_add_left (le_of_not_gt hi) _
  exact (show clip T.f b x i = 0 by
    by_cases h : i < b
    · rw [clip_at _ _ h, in_words.mp hx _ he]
    exact in_words.mp (clip_mem T.f b x) _ (le_of_not_gt h)).trans
      (in_words.mp (T.tip.mem x) i (le_of_not_gt hi)).symm

lemma flat_duet (hx : x ∈ words p T.n) (hr : T.t ≤ b) :
    duet g ⟨T.f, b⟩ T.tip t x =
    flatMix g b T.t (clip T.f b t) (T.tip.take x) := by
  have hh : T.tip.take x ∈ words p b :=
    in_words.mpr (fun i hi => in_words.mp (T.tip.mem _) i (hr.trans hi))
  rw [flatMix_eq, clip_self (show T.tip.take x ∈ words p T.t from T.tip.mem x),
    clip_sub, clip_self hh, clip_self (clip_mem _ _ _)]
  unfold duet factor
  rw [Leaf.take_sub, Stage.take_tip hx hr]
  simp only [Leaf.part, Stage.tip, Nat.sub_self, Leaf.take]

namespace Band

lemma next_key (h : Band T S g τ σ X Y t W) (hn : Near T S)
    (hc : Curve c.D g) (hp : 2 < p) (hp' : 2 * c.M * c.J ≤ p)
    (hk : Fixed W T.key) : Fixed W S.key := by
  intro x hx y hy
  rw [Stage.key_eq]
  intro i hi
  rcases lt_or_ge i T.h with hi' | hi'
  · exact Stage.key_eq.mp (hk x hx y hy) _ hi'
  obtain ⟨l, hl, hv⟩ := front_cover (hi.trans S.hlt)
  have he := (in_front.mp hl).1
  have hh := he.boundary.resolve_right (fun h => hi.not_ge (h.trans hv.1))
  have hw : l ∉ welds T S := fun hw => (hn.weld_early hw).not_gt (hi'.trans_lt hv.2)
  have ht := hn.frozen hl (hh.trans hn.floor) hw
  exact Leaf.take_ext.mp (h.ordered hn hc hp hp' ht hl (h.visible (.inr hk) (.inl hh))
    x hx y hy) _ hv

lemma next_full (h : Band T S g τ σ X Y t W) (hn : Near T S)
    (hc : Curve c.D g) (hp : 2 < p) (hp' : 2 * c.M * c.J ≤ p)
    (hk : Fixed W T.key) : Fixed W (clip 0 T.f) := by
  intro x hx y hy
  rw [clip_eq]
  simp only [zero_add]
  intro i hi
  rcases lt_or_ge i T.h with hi' | hi'
  · exact Stage.key_eq.mp (hk x hx y hy) _ hi'
  obtain ⟨l, hl, hv⟩ := front_cover (hi.trans_le (f_le hn.lt.le))
  have he := (in_front.mp hl).1
  have hh := (hn.cuts_partial he).resolve_right (fun h => hi.not_ge (h.trans hv.1))
  have hw : l ∉ welds T S := fun hw => (hn.weld_early hw).not_gt (hi'.trans_lt hv.2)
  have ht := hn.frozen hl hh hw
  have hs := h.next_key hn hc hp hp' hk
  exact Leaf.take_ext.mp (h.ordered hn hc hp hp' ht hl (h.visible (.inr hk) (.inr hs))
    x hx y hy) _ hv

theorem near (h : Band T S g τ σ X Y t W) (hn : Near T S)
    (hc : Curve c.D g) (hp : 2 < p) (hp' : 2 * c.M * c.J ≤ p)
    (hx : Palette g T.d c.J T.t X) : W.card ≤ 16 * c.J := by
  apply count_bind (h.head_price hn hc hp hp')
  intro V hv hk
  have ha := h.subset hv
  have hs := ha.next_key hn hc hp hp' hk
  have hf := ha.next_full hn hc hp hp' hk
  obtain ⟨r, hr, ht, hu⟩ := hn.tip
  have hh := (ha.visible (l := T.tip) (.inr hk) (.inr hs)).duet_eq
    (in_leaves.mpr (.inl rfl)) hu (show T.tip.Inside ⟨T.f, T.d * r⟩ from
      ⟨le_rfl, Nat.add_le_add_left ht.le _⟩)
  have he : (V.image T.tip.take).card = V.card := by
    apply card_image_iff.mpr
    intro x h1 y h2 he'
    apply word_ext (ha.word h1) (ha.word h2)
    intro i hi
    rcases lt_or_ge i T.f with h' | h'
    · simpa only [zero_add] using clip_eq.mp (hf x h1 y h2) i h'
    exact Leaf.take_ext.mp he' i ⟨h', hi⟩
  rw [← he]
  apply hx.safe hr ((Nat.zero_le _).trans_lt ht) ht.le _ (t := clip T.f (T.d * r) t)
  · intro a ha' b hb'
    obtain ⟨x, h1, rfl⟩ := mem_image.mp ha'
    obtain ⟨y, h2, rfl⟩ := mem_image.mp hb'
    rw [← flat_duet (ha.word h1) ht.le, ← flat_duet (ha.word h2) ht.le]
    exact hh x h1 y h2
  · intro a ha'
    obtain ⟨x, h1, rfl⟩ := mem_image.mp ha'
    exact (Stage.valid_mem.mp (ha.low _ h1)).2.2

end Band

end Erdos749.Orchard
