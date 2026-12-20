import Erdos749.OrchardAssign

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]
variable {D i j a k : ℕ} {l u v : Leaf} {S : Finset Leaf}
variable {T : Finset (Tape p)} {g : ℕ → ZMod p} {t x y : Tape p}

def factor (g : ℕ → ZMod p) (l : Leaf) (x : Tape p) : Tape p := deck g l.b (l.take x)

def duet (g : ℕ → ZMod p) (u l : Leaf) (t x : Tape p) : Tape p :=
  factor g l x + u.part l (factor g u (t - x))

def Fixed {A B : Type} (T : Finset A) (f : A → B) :=
  ∀ x ∈ T, ∀ y ∈ T, f x = f y

lemma Fixed.subset {A B : Type} {T U : Finset A} {f : A → B} (h : Fixed T f)
    (hu : U ⊆ T) : Fixed U f := fun x hx y hy => h x (hu hx) y (hu hy)

lemma Fixed.one {A B : Type} [DecidableEq B] {T : Finset A} {f : A → B}
    (h : Fixed T f) : (T.image f).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  exact h x hx y hy

lemma duet_self (g : ℕ → ZMod p) (l : Leaf) (t x : Tape p) :
    duet g l l t x = factor g l x + factor g l (t - x) := by
  unfold duet Leaf.part factor deck
  rw [Nat.sub_self, clip_self (graph_mem _ _ _)]

lemma Curve.swap (hc : Curve D g) (hp : 2 < p) (hl : 0 < l.b)
    (h : duet g l l t x = duet g l l t y) :
    l.take x = l.take y ∨ l.take x = l.take (t - y) := by
  rw [duet_self, duet_self] at h
  refine graph_alt (y := l.take (t - x)) (hc.nz _) hp hl (l.mem _) (l.mem _) (l.mem _) ?_ h
  rw [Leaf.take_sub, Leaf.take_sub, add_sub_cancel, add_sub_cancel]

lemma Curve.two (hc : Curve D g) (hp : 2 < p) (hl : 0 < l.b)
    (h : Fixed T (duet g l l t)) : (T.image l.take).card ≤ 2 := by
  rcases T.eq_empty_or_nonempty with hT | ⟨y, hy⟩
  · simp [hT]
  have hs : T.image l.take ⊆ {l.take y, l.take (t - y)} := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    simpa only [mem_insert, mem_singleton] using hc.swap hp hl (h x hx y hy)
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

lemma mix_duet (g : ℕ → ZMod p) (t x : Tape p)
    (hv : l.Inside u) (ha : Leaf.align d u l) :
    mix g u.b d (Leaf.reduce d u l) (g u.b) (u.take t) (u.take x) = duet g u l t x := by
  rw [mix, Leaf.recovered ha, Leaf.recovered ha, (Leaf.recover ha).2, hv.part, ← Leaf.take_sub]
  rfl

/-- Local price, including frozen coordinates in the same upper block. -/
theorem Curve.price (hc : Curve D g) (hp : 2 < p) (hd : Dyad d) (he : d * r = u.b)
    (hr : r ≤ D) (hu : 0 < u.b) (hs : Apart S) (hg : Grid d u S)
    (hf : Frozen u S T) (hm : ∀ l ∈ S, l.Inside u → Fixed T (duet g u l t)) :
    (T.image u.take).card ≤ 2 ^ r := by
  by_cases h : u ∈ S
  · have hh : 0 < r := Nat.pos_of_ne_zero fun hr => by simp [← he, hr] at hu
    exact (hc.two hp hu (hm u h u.self)).trans (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hh.ne')
  apply hc.safe hd he hu hr (clean hd.pos he hs hg)
    (fun i _ => clean_strict he hu hg h i) (u.take t)
  · intro x hx
    obtain ⟨x, -, rfl⟩ := mem_image.mp hx
    exact u.mem x
  · intro a ha b hb i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    refine ⟨hf.unit_eq hd.pos he hs hg hx hy hi, fun hh => ?_⟩
    obtain ⟨l, hl, hv, -, h'⟩ := pick_live hh
    rw [h', mix_duet _ _ _ hv (hg _ hl hv), mix_duet _ _ _ hv (hg _ hl hv)]
    exact hm l hl hv x hx y hy

end Erdos749.Orchard
