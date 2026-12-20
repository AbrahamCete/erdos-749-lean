import Erdos749.TridentMiddle

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trident
open Trellis Harbor

open scoped BigOperators
open Function
open Page (Covers)
open Erdos749.Packets.Lift (Slopes slopes_exist two_roots)
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


abbrev Hall (p : ℕ) := Box p 750 × Box p 625
abbrev Tower (p : ℕ) := Hall p × Box p 675
abbrev House (p : ℕ) := Tower p × Box p 450
abbrev Toss (p : ℕ) := Tower p → Box p 450

def weight (d : ℕ) := (3:ℝ)^d

lemma weight_one (d : ℕ) : 1 ≤ weight d := one_le_pow₀ (by norm_num)

def stage₁ := 3*(weight 750*weight 625)
def stage₂ := 3*(stage₁*weight 675)
def bill := (stage₂*weight 450)/3
def ceiling := 18^750 * 18^625 * 18^675 * 18^450

lemma stage_one : 1 ≤ stage₁ := one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_mul_of_one_le_of_one_le (weight_one _) (weight_one _))

lemma stage_two : 1 ≤ stage₂ := one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_mul_of_one_le_of_one_le stage_one (weight_one _))

lemma bill_pos : 0 < bill := div_pos (lt_of_lt_of_le zero_lt_one
  (one_le_mul_of_one_le_of_one_le stage_two (weight_one _))) (by norm_num)

lemma ceiling_pos : 0 < ceiling := by unfold ceiling;positivity

variable [Fact p.Prime]

lemma hall_card (p : ℕ) [Fact p.Prime] : Fintype.card (Hall p) = p^2750 := by
  rw [Fintype.card_prod,box_card,box_card,← pow_add]

lemma tower_card (p : ℕ) [Fact p.Prime] : Fintype.card (Tower p) = p^4100 := by
  rw [Fintype.card_prod,hall_card,box_card,← pow_add]

lemma volume (S : Slopes p) (d : ℕ) :
    ((cones S d).card:ℝ) ≤ weight d * (p:ℝ)^d := by
  unfold weight
  exact_mod_cast cones_card S d

structure Site (p : ℕ) [Fact p.Prime] where
  S : Slopes p
  G : House p ≃ₗ[ZMod p] House p
  f : Box p 750 → Box p 625
  g : Hall p → Box p 675

set_option synthInstance.maxSize 512

namespace Site
variable (L : Site p)

def base := attachRows (attachRows (cones L.S 750) (cones L.S 625) L.f) (cones L.S 675) L.g

def layer (w : Toss p) := returnSet L.G (attachRows L.base (cones L.S 450) w)

theorem bound (w v : Toss p) : Bound (L.layer w) (L.layer v) ceiling :=
  ((((cones_cap L.S 750).rows (cones_cap L.S 625) L.f L.f).rows
    (cones_cap L.S 675) L.g L.g).rows (cones_cap L.S 450) w v).transport L.G

theorem cover (w v : Toss p) : Covers (L.layer w) (L.layer v) :=
  transported L.G (rows (rows (rows (cones_full L.S 750) (cones_full L.S 625) L.f L.f)
    (cones_full L.S 675) L.g L.g) (cones_full L.S 450) w v)

def Good (s : Finset (House p)) := ∀ t,
  Light (fun w : Toss p => (mixed s (L.layer w) t : ℝ)) 6 (bill * rate p s)

theorem light {s : Finset (House p)} (hf : Lines (ZMod p) s (fun x => (L.G x).1))
    (ht : fit p 2050 stage₂ s (fun x => (L.G x).1) L.base) : L.Good s := by
  intro t
  let H := (LinearMap.snd (ZMod p) (Tower p) (Box p 450)).comp L.G.toLinearMap
  have hh := line_light (F:=fun x => (L.G x).1) L.S H (fun x y he => L.G.injective he) hf L.base (L.G t)
  have he : (fun x => ((L.G x).1,H x)) = (L.G : House p → House p) := by funext;rfl
  rw [he] at hh
  simp only [layer,mixed_return]
  have h65 : (0:ℝ) < 6 := by norm_num
  refine Light.weaken (a := bill * rate p s) hh h65 ?_
  apply (fitting (Fact.out (p:=p.Prime)).pos stage_two (weight_one _)
    (box_card _ _) (volume L.S 450) ht _).trans
  rw [show 2050+450=2500 by decide,bill,rate]
  exact le_of_eq (by ring)

end Site

end Erdos749.Trident
