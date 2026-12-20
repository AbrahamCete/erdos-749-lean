import Erdos749.CanopyShell

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}

structure Span (c : Config) (s : ℕ) (l : Leaf) : Prop where
  power : c.tower s
  base : s ∣ l.a
  pos : 0 < l.b
  width : l.b ≤ s
  mark : ∀ {d}, c.tower d → d < s → d ∣ l.b

namespace Span

lemma nested (hl : Span c d l) (hu : Span c s u) (h : d < s)
    (hi : l.Hit i) (hj : u.Hit i) : l.Inside u := by
  have hb := (hl.power.div hu.power h.le).trans hu.base
  have he := dvd_add hb (hu.mark hl.power h)
  constructor
  · by_contra! hh
    have := Orchard.gap hl.base hb hh
    have := hl.width
    obtain ⟨_, hi⟩ := hi
    have := hj.1
    unfold Leaf.stop at hi
    omega
  · have := hi.1.trans_lt hj.2
    exact (Nat.add_le_add_left hl.width _).trans (Orchard.gap hl.base he this)

lemma same_start (hl : Span c s l) (hu : Span c s u)
    (hi : l.Hit i) (hj : u.Hit i) : l.a = u.a := by
  have := hl.width; have := hu.width
  unfold Leaf.Hit Leaf.stop at hi hj
  rcases lt_trichotomy l.a u.a with h | h | h
  · have := Orchard.gap hl.base hu.base h; omega
  · exact h
  · have := Orchard.gap hu.base hl.base h; omega

lemma comparable (hl : Span c d l) (hu : Span c s u)
    (hi : l.Hit i) (hj : u.Hit i) : l.Inside u ∨ u.Inside l := by
  rcases lt_trichotomy d s with h | rfl | h
  · exact Or.inl (hl.nested hu h hi hj)
  · have := hl.same_start hu hi hj
    unfold Leaf.Inside
    omega
  · exact Or.inr (hu.nested hl h hj hi)

lemma aligned (hl : Span c s l) (hd : c.tower d) (h : d ≤ l.b) : d ∣ l.a ∧ d ∣ l.b := by
  have he := h.trans hl.width
  refine ⟨(hd.div hl.power he).trans hl.base, ?_⟩
  rcases he.eq_or_lt with rfl | h'
  · exact (show d = l.b by have := hl.width; omega) ▸ dvd_rfl
  · exact hl.mark hd h'

end Span

structure Fuse (c : Config) (s : ℕ) (l : Leaf) : Prop where
  power : c.tower s
  base : c.H*s ∣ l.a
  step : s ∣ l.b
  wide : s < l.b
  width : l.b ≤ c.H*s

namespace Fuse

lemma span (h : Fuse c s l) : Span c (c.H*s) l :=
  ⟨h.power.up, h.base, h.power.pos.trans h.wide, h.width,
    fun hd he => (hd.div h.power
      (Nat.le_of_mul_le_mul_left (hd.jump h.power.up he) c.hp)).trans h.step⟩

lemma start (h : Fuse c s l) : s ∣ l.a := (dvd_mul_left _ _).trans h.base
lemma tip (h : Fuse c s l) : s ∣ l.stop := dvd_add h.start h.step

end Fuse

def Ready (S : Shell c) (l : Leaf) :=
  (c.tower l.b ∧ l.b ∣ l.a ∧ l.b ≤ S.b ∧ l.stop ≤ S.n) ∨
    ∃ s, Fuse c s l ∧ 2*l.stop + 17*s ≤ 2*S.n

namespace Ready

lemma span (hl : Ready S l) : ∃ s, Span c s l := by
  rcases hl with ⟨h, ha, -⟩ | ⟨_, hf, -⟩
  · exact ⟨_, ⟨h, ha, h.pos, le_rfl, fun hd he => hd.div h he.le⟩⟩
  · exact ⟨_, hf.span⟩

lemma pos (hl : Ready S l) : 0 < l.b := hl.span.choose_spec.pos

lemma last (hl : Ready S l) : l.stop ≤ S.n := by
  rcases hl with ⟨-, -, -, h⟩ | ⟨_, -, h⟩ <;> omega

lemma left (hl : Ready S l) : l.Hit l.a := ⟨le_rfl, Nat.lt_add_of_pos_right hl.pos⟩

lemma mono (hl : Ready T l) (h : T.n ≤ S.n) : Ready S l := by
  rcases hl with ⟨hp, ha, hb, hv⟩ | ⟨s, hf, he⟩
  · exact Or.inl ⟨hp, ha, hb.trans (Shell.mono h), hv.trans h⟩
  · exact Or.inr ⟨s, hf, by omega⟩

lemma comparable (hl : Ready T l) (hu : Ready S u) (hi : l.Hit i) (hj : u.Hit i) :
    l.Inside u ∨ u.Inside l := hl.span.choose_spec.comparable hu.span.choose_spec hi hj

lemma aligned (hl : Ready S l) (hd : c.tower d) (h : d ≤ l.b) : d ∣ l.a ∧ d ∣ l.b :=
  hl.span.choose_spec.aligned hd h

lemma crosses (hl : Ready S l) (hd : c.tower d) (hb : S.b ≤ d) (hh : d ∣ i)
    (hn : S.n ≤ i + 8*d) (ha : l.a < i) : l.stop ≤ i := by
  rcases hl with ⟨hp, hm, hv, -⟩ | ⟨s, hf, he⟩
  · exact Orchard.gap hm ((hp.div hd (hv.trans hb)).trans hh) ha
  rcases lt_or_ge s d with hs | hs
  · have hh' := Orchard.gap hf.base ((hf.power.up.div hd (hf.power.jump hd hs)).trans hh) ha
    exact (Nat.add_le_add_left hf.width _).trans hh'
  · omega

end Ready

end Erdos749.Canopy
