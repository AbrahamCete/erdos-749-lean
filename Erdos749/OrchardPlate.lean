import Erdos749.OrchardColour

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]
variable {D i j a k : ℕ} {l u v : Leaf} {S : Finset Leaf}
variable {T : Finset (Tape p)} {g : ℕ → ZMod p} {t x y : Tape p}
variable {J w q : ℕ}

def flatMix (g : ℕ → ZMod p) (b q : ℕ) := duet g ⟨0, b⟩ ⟨0, q⟩

lemma flatMix_eq (g : ℕ → ZMod p) (b q : ℕ) (u x : Tape p) :
    flatMix g b q u x =
      deck g q (clip 0 q x) + clip 0 q (deck g b (clip 0 b (u - x))) := by
  rfl

lemma flatMix_clip (g : ℕ → ZMod p) (q : ℕ) (hb : b ≤ w) (t x : Tape p) :
    flatMix g b q (clip 0 w t) x = flatMix g b q t x := by
  rw [flatMix_eq, flatMix_eq, clip_sub, clip_sub, clip_clip t (by simpa using hb), zero_add]

lemma Curve.plate (hc : Curve D g) (hp : 2 < p) (hd : Dyad d) (he : d * r = b)
    (hr : r ≤ D) (hb : 0 < b) (hq : d ∣ q) (hl : q ≤ b)
    (hT : T ⊆ words p q) (h : Fixed T (flatMix g b q t)) : T.card ≤ 2 ^ r := by
  let l := Leaf.mk 0 q
  let u := Leaf.mk 0 b
  have hv : l.Inside u := ⟨le_rfl, Nat.add_le_add_left hl _⟩
  have hs : Apart {l} := by
    intro x hx y hy _ _ _
    exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  have hg : Grid d u {l} := by
    intro x hx _
    rw [mem_singleton.mp hx]
    exact ⟨dvd_zero _, hq⟩
  have hf : Frozen u {l} T := by
    intro x hx y hy i _ hi
    refine ⟨l, mem_singleton_self _, hv, Nat.zero_le _, ?_⟩
    change i < 0 + q
    by_contra! h'
    have hq' : q ≤ i := by omega
    exact hi ((in_words.mp (hT hx) _ hq').trans (in_words.mp (hT hy) _ hq').symm)
  have he' : T.image u.take = T := by
    refine Eq.trans (image_congr (g := id) ?_) image_id
    intro x hx
    apply clip_self
    rw [in_words]
    exact fun i hi => in_words.mp (hT hx) _ (hl.trans hi)
  rw [← he']
  apply hc.price (t := t) hp hd he hr hb hs hg hf
  intro l' h' _
  rw [mem_singleton.mp h']
  exact h

def tray (g : ℕ → ZMod p) (b q : ℕ) (t x : Tape p) :=
  (words p q).filter fun y => flatMix g b q t y = flatMix g b q t x

lemma tray_fixed (g : ℕ → ZMod p) (b q : ℕ) (t x : Tape p) :
    Fixed (tray g b q t x) (flatMix g b q t) :=
  fun _ hu _ hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm

def shelves (g : ℕ → ZMod p) (d J q : ℕ) : Finset (Finset (Tape p)) :=
  ((range (J + 1)).filter (fun r => 0 < d * r ∧ q ≤ d * r)).biUnion fun r =>
    ((words p (d * J)) ×ˢ words p q).image fun pair => tray g (d * r) q pair.1 pair.2

lemma shelves_size (g : ℕ → ZMod p) (d J q : ℕ) :
    (shelves g d J q).card ≤ (J + 1) * (p ^ (d * J) * p ^ q) := by
  apply le_trans _ (Nat.mul_le_mul_right _ ((card_filter_le (range (J + 1)) (fun r => 0 < d * r ∧ q ≤ d * r)).trans
    (le_of_eq (card_range _))))
  apply card_biUnion_le_card_mul
  intro r _
  apply card_image_le.trans
  rw [card_product, words_card, words_card]

lemma Curve.shelves (hc : Curve D g) (hp : 2 < p) (hd : Dyad d) (hJ : J ≤ D)
    (hq : d ∣ q) {T : Finset (Tape p)} (ht : T ∈ shelves g d J q) :
    T ⊆ words p q ∧ T.card ≤ 2 ^ J := by
  obtain ⟨r, hr, h⟩ := mem_biUnion.mp ht
  obtain ⟨hr, hb, hl⟩ := mem_filter.mp hr
  have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
  obtain ⟨⟨t, x⟩, -, rfl⟩ := mem_image.mp h
  exact ⟨filter_subset _ _, (hc.plate hp hd rfl (hr'.trans hJ) hb hq hl
    (filter_subset _ _) (tray_fixed g _ _ t x)).trans (Nat.pow_le_pow_right (by decide) hr')⟩

end Erdos749.Orchard
