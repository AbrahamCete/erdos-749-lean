import Erdos749.TridentProject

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


variable [Fact p.Prime]

variable {V A : Type} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup A]
    {s : Finset V} {F : V → A}

theorem line_gain (S : Slopes p) (H : V →ₗ[ZMod p] Box p d)
    (hi : Injective fun x => (F x,H x)) (hf : Lines (ZMod p) s F)
    (t a : A) (u b : Box p d) :
    (passing s (back F t) (back H u) (cones S d) a b).card ≤ 6 := by
  by_cases hh : 1 < (passing s (back F t) (back H u) (cones S d) a b).card
  · obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp hh
    obtain ⟨⟨hx,hx'⟩,_⟩ := mem_passing.mp hx
    obtain ⟨⟨hy,hy'⟩,_⟩ := mem_passing.mp hy
    have he : F y=F x := sub_right_inj.mp (hy'.trans hx'.symm)
    have hg : H x-H y ≠ 0 := sub_ne_zero.mpr fun h => hn (hi (Prod.ext he.symm h))
    apply le_trans _ (cones_line S (u-H x-b) _ hg)
    apply card_le_card_of_surjOn fun k : ZMod p => x+k • (y-x)
    intro z hz
    obtain ⟨⟨hz,hz'⟩,hu⟩ := mem_passing.mp hz
    have hzF : F z=F x := sub_right_inj.mp (hz'.trans hx'.symm)
    obtain ⟨k,hk⟩ := hf x hx y hy z hz hn he hzF
    have ht : x+k • (y-x) = z := by rw [hk,add_sub_cancel]
    refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,ht⟩
    change u-H z-b ∈ cones S d at hu
    rw [← ht,map_add,map_smul,map_sub,smul_sub] at hu
    rw [smul_sub,show u-H x-b + (k • H x - k • H y) =
      u-(H x+(k • H y-k • H x))-b by abel]
    exact hu
  omega

variable [Fintype A] [DecidableEq A]

theorem line_light (S : Slopes p) (H : V →ₗ[ZMod p] Box p d)
    (hi : Injective fun x => (F x,H x)) (hf : Lines (ZMod p) s F)
    (D : Finset A) (t : A × Box p d) :
    Light (fun w : A → Box p d =>
      hits s (back (fun x => (F x,H x)) t) (attachRows D (cones S d) w)) 6
      (hits s (back F t.1) D * ((cones S d).card / (Fintype.card (Box p d) : ℝ))) := by
  apply Loom.change_fintype
  exact rows_light (by norm_num)
    (fun a b => gain_le (by norm_num) (by exact_mod_cast line_gain S H hi hf t.1 a t.2 b))

end Erdos749.Trident
