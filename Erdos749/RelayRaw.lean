import Erdos749.RelayBins

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Frames
variable (a : Frames) {k l : ℕ} {s : a.Region} {x y u v : a.Label}

def A := 2^a.h
def emit (p j : ℕ) := if p = 0 then 0 else a.clock.s.x j p
def raw (k : ℕ) (x : a.Label) : Word :=
  fun i => if i < k then a.emit (x (a.lamp i)) (a.load i (a.lamp i)) else 0
def words (s : a.Region) (k : ℕ) := (a.labels s k).image (a.raw k)

lemma positive : 0 < a.A := pow_pos (by decide) _

lemma short (k x) : Short k a.A (a.raw k x) := by
  constructor
  · intro i hi
    simp only [raw,hi,↓reduceIte,emit]
    split_ifs
    · exact a.positive
    · exact a.clock.s.x_lt _ _
  · intro i hi
    simp [raw,not_lt.mpr hi]

lemma small (s : a.Region) (k) : Small k a.h (a.words s k) := by
  intro u hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  exact a.short k x

lemma raw_sum (k : ℕ) (s : a.Region) (x : a.Label) :
    a.raw k (a.cut s x) + a.raw k (a.cut sᶜ x) = a.raw k x := by
  funext i
  by_cases hs : a.lamp i ∈ s <;> simp [raw,cut,hs,emit]

lemma emits (hx : x ∈ a.labels s k) {j : ℕ} (hj : j < k) {i : Fin a.m}
    (hi : i ∈ s) (hm : a.lamp j = i) :
    a.raw k x j = a.clock.s.x (a.load j i) (x i) := by
  have ht := ((a.clock.s.selected _).prime _ (a.inside hx hi)).ne_zero
  simp [raw,hj,hm,emit,ht]

lemma injective (k : ℕ) (s : a.Region) :
    Set.InjOn (a.raw k) ↑(a.labels s k) := by
  intro x hx y hy he
  funext i
  by_cases hi : i ∈ s
  · apply a.clock.s.shell_inj (a.inside hx hi) (a.inside hy hi)
    intro j hj
    obtain ⟨r,hr,h1,h2⟩ := a.at_row hj
    have hu := hr.trans_le (a.early k)
    simpa only [a.emits hx hu hi h1,a.emits hy hu hi h1,h2] using congrFun he r
  · exact (a.outside hx hi).trans (a.outside hy hi).symm

lemma words_size (hk : a.start ≤ k) (s : a.Region) :
    (a.words s k).card = 2^(a.size s k) := by
  rw [words,card_image_of_injOn (a.injective k s),a.labels_size hk]

lemma split_align (hl : l ≤ k) (hx : x ∈ a.labels s k) (hy : y ∈ a.labels s l)
    (hu : u ∈ a.labels s k) (hv : v ∈ a.labels s l)
    (he : Aligned l (a.raw k x,a.raw l y) (a.raw k u,a.raw l v))
    {i : Fin a.m} (hi : i ∈ s) :
    a.clock.s.aligned (a.load l i) (x i) (y i) (u i) (v i) := by
  intro j hj
  obtain ⟨r,hr,h1,h2⟩ := a.at_row hj
  have h := hr.trans_le hl
  simpa only [a.emits hx h hi h1,a.emits hy hr hi h1,a.emits hu h hi h1,
    a.emits hv hr hi h1,h2] using he r hr

lemma precision {i : Fin a.m} (l : ℕ) : a.cycles l i ≤ a.load l i :=
  a.mono (a.early l) _

lemma ordered_clock {i : Fin a.m} (hl : l ≤ k) : a.cycles l i ≤ a.cycles k i :=
  a.mono (a.ordered hl) _

lemma lock {i : Fin a.m} (hk : a.cycles k i ≤ a.load l i)
    (hx : x ∈ a.labels s k) (hy : y ∈ a.labels s l)
    (hu : u ∈ a.labels s k) (hv : v ∈ a.labels s l)
    (he : a.clock.s.aligned (a.load l i) (x i) (y i) (u i) (v i)) (hi : i ∈ s) :
    (x i,y i) = (u i,v i) ∨ (x i,y i) = (v i,u i) := by
  have hp := a.inside hx hi
  have hq := a.inside hy hi
  have hr := a.inside hu hi
  have hs := a.inside hv hi
  have h1 := a.clock.s.selected (a.cycles k i)
  have h2 := a.clock.s.selected (a.cycles l i)
  have hz : a.clock.s.width (a.cycles k i) (a.load l i) = 0 := by
    apply a.clock.s.inactive_zero
    have hm := Nat.mul_le_mul_left a.e hk
    have hw := (h2.late _ hq).trans (a.precision l)
    unfold Tagged.Scheme.start at hw
    unfold Tagged.Scheme.Active
    change ¬a.h*a.load l i ≤ 1 + a.e*(a.cycles k i+a.load l i)
    unfold h
    have hh : 16 ≤ a.load l i := by omega
    linarith only [hm,hh]
  have ht : a.clock.s.P (a.cycles l i) ≤ a.clock.s.P (a.load l i) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (a.precision l))
  have hl := a.clock.s.product_close he (h1.prime _ hp).pos (h2.prime _ hq).pos
    (h1.prime _ hr).pos (h2.prime _ hs).pos (h1.size _ hp) ((h2.size _ hq).trans ht)
    (h1.common _ hp _ hr) (h2.common _ hq _ hs)
  have hu' := a.clock.s.product_close he.flip (h1.prime _ hr).pos (h2.prime _ hs).pos
    (h1.prime _ hp).pos (h2.prime _ hq).pos (h1.size _ hr) ((h2.size _ hs).trans ht)
    (h1.common _ hr _ hp) (h2.common _ hs _ hq)
  exact a.clock.s.swapped (mem_product.mpr ⟨hp,hq⟩) (mem_product.mpr ⟨hr,hs⟩) (by dsimp; omega)

end Frames

end Erdos749.Relay
