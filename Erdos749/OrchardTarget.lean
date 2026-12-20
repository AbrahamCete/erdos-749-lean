import Erdos749.OrchardForms

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]
variable {s : Layout}
open Submodule

def deck (g : ℕ → ZMod p) (n : ℕ) (x : Tape p) : Tape p := graph n (g n) x

def track (d : ℕ) (l : Leaf) (x : Tape p) := clip (d * l.a) (d * l.b) x

/-- Both sides of a single interval's check equation. -/
def mix (g : ℕ → ZMod p) (n d : ℕ) (l : Leaf) (a : ZMod p) (t x : Tape p) :=
  deck g (d * l.b) (track d l x) + track d l (graph n a (t - x))

def congruent (g : ℕ → ZMod p) (n d r : ℕ) (s : Layout) (a : ZMod p)
    (t x y : Tape p) : Prop :=
  ∀ i < r, ((s i).b = 0 → unit d i x = unit d i y) ∧
    ((s i).b ≠ 0 → mix g n d (s i) a t x = mix g n d (s i) a t y)

def Safe (g : ℕ → ZMod p) (n d r : ℕ) (s : Layout) (a : ZMod p) : Prop :=
  ∀ (t : Tape p) (T : Finset (Tape p)), T ⊆ words p n →
    (∀ x ∈ T, ∀ y ∈ T, congruent g n d r s a t x y) → T.card ≤ 2 ^ r

def slope (g : ℕ → ZMod p) (n d r : ℕ) (s : Layout) (i : Fin r) (x : Tape p) :=
  if (s i.val).b = 0 then 0 else
    (prime p (g (d * (s i.val).b)))⁻¹ * spot d i.val (s i.val) (graph n 1 x)

theorem slope_square (g : ℕ → ZMod p) (hd : Dyad d) (he : d * r = n)
    (hn : 0 < n) (hs : Clean r s) (i : Fin r) :
    slope g n d r s i ∈ linear (coordinate p d r s) ^ 2 := by
  unfold slope
  by_cases h : (s i.val).b = 0
  · simp only [h, ↓reduceIte]
    exact zero_mem _
  simp only [h, ↓reduceIte]
  exact Submodule.smul_mem _ _ (spot_square p hd he hn hs i)

theorem mix_read {l : Leaf} (g : ℕ → ZMod p) (n d i : ℕ) (a : ZMod p) (t x : Tape p)
    (h : l.b ≠ 0) :
    orbit p (d * (i - l.a)) (read (d * l.b) (mix g n d l a t x)) =
    prime p (g (d * l.b)) * spot d i l x ^ 2 + spot d i l (graph n a (t - x)) := by
  simp only [mix, deck, track, read_add, graph_read, spot, h, ↓reduceIte, map_add,
    map_mul, map_pow, prime_fixed]

lemma slope_formula {g : ℕ → ZMod p} (hd : Dyad d) (he : d * r = n)
    (hn : 0 < n) (hs : Clean r s) (i : Fin r) (h : (s i.val).b ≠ 0)
    (hg : g (d * (s i.val).b) ≠ 0) (a : ZMod p) (t x : Tape p) :
    coordinate p d r s i x ^ 2 + prime p a * slope g n d r s i x =
    (prime p (g (d * (s i.val).b)))⁻¹ *
      (orbit p (d * (i.val - (s i.val).a))
        (read (d * (s i.val).b) (mix g n d (s i.val) a t x)) -
        spot d i.val (s i.val) (graph n a (t - x) - graph n a x)) := by
  have hg' : prime p (g (d * (s i.val).b)) ≠ 0 :=
    fun e => hg ((prime p).injective (e.trans (map_zero _).symm))
  rw [mix_read _ _ _ _ _ _ _ h, spot_sub, spot_scale a x hd he hn hs i]
  simp only [coordinate, slope, h, ↓reduceIte]
  field_simp
  ring

end Erdos749.Orchard
