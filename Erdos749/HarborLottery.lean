import Erdos749.HarborOdds

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators
open Function
variable {G : Type} [AddCommGroup G] {s t : Finset G} {x y z : G} {C k v : ℕ}

variable [Fintype G]
variable {Ω : Type} [Fintype Ω] {f : Ω → Finset G} {Q : ℕ} {η b B u : ℝ}

abbrev Draw (Ω G : Type) (k : ℕ) := (Tags k → Ω) × Phase G k

def tile (f : Ω → Finset G) (w : Draw Ω G k) : Finset G :=
  gather (paint (f ∘ w.1) w.2)

omit [Fintype G] [Fintype Ω] in
lemma tile_size (hs : ∀ i, (f i).card = v) (w : Draw Ω G k) :
    (tile f w).card ≤ 2*k*v := by
  apply gather_size
  simp [paint, hs]

omit [Fintype G] [Fintype Ω] in
lemma tile_cap (hc : ∀ i j, Bound (f i) (f j) C) (w : Draw Ω G k) :
    Bound (tile f w) (tile f w) (2*k*(2*k*C)) :=
  mixed_self _ (paint_cap (fun _ _ => hc _ _) _)

lemma tile_coverage [Nonempty Ω] (hs : ∀ i, (f i).card = v)
    (hc : ∀ i j, Bound (f i) (f j) C)
    (hm : 0 < mean G k v) (hη : 0 < η) (h : 4*C ≤ η * mean G k v) :
    Safe (fun w : Draw Ω G k => (lost (tile f w) : ℝ) ≤ η * Fintype.card G) (1/4) :=
  avg_right (P := fun i j => (lost (tile f (i,j)) : ℝ) ≤ η * Fintype.card G)
    fun _ => coverage (fun _ => hs _) (fun _ => hc _ _) hm hη h

lemma tile_light (hb : 0 < b)
    (h : ∀ z, Light (fun i => (mixed s (f i) z : ℝ)) b u) (z : G) :
    Light (fun w : Draw Ω G k => (mixed (tile f w) s z : ℝ)) b (2*k*u) := by
  apply left_light (fun i j => (mixed (tile f (i,j)) s z : ℝ))
  intro j
  have ha := independent (ι := Tags k) (fun i w => (mixed s (f w) (z-j i) : ℝ))
    (fun _ => u) (fun _ => h _)
  rw [sum_const, nsmul_eq_mul, card_univ, show Fintype.card (Tags k) = 2*k by simp [Tags],
    Nat.cast_mul, Nat.cast_ofNat] at ha
  refine smaller hb (Loom.change_fintype ha) ?_
  intro i
  apply (Nat.cast_le.mpr (mixed_sum (paint (f ∘ i) j) s z)).trans
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro r _
  have hs : slide s 0 = s := by ext; simp
  rw [paint, comp_apply, mixed_symm]
  rw [← hs, mixed_shift, zero_add, hs]

end Erdos749.Harbor
