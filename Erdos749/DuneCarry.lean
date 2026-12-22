import Erdos749.DuneStencil

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Dune
open Trellis Trident
open Beacon (wing wing_sub wings wing_size slice slice_sub slice_size code_size code_ship
  garage mass_bound factor Mark pencil)
open Function
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {V W Ω : Type} [AddCommGroup V] [AddCommGroup W]
  [Fintype W] [Fintype Ω] {X : Finset V} {Y : Finset W}
  {f : Ω → Finset W} {b D E : ℝ}

omit [Fintype W] in
lemma Lace.relax (h : Lace Y f b D) (hb : 0 < b) (hd : D ≤ E) : Lace Y f b E :=
  fun hs z => (h hs z).weaken hb (mul_le_mul_of_nonneg_left hd (by positivity))

lemma Lace.code (R : Codec V W c m) (hc : 0 < c) (hb : 0 < b)
    (h : Lace (X.image R.read) f b D) :
    Lace X (fun w => R.code (f w)) (c*m*b) (c*m*(c*D)) := by
  intro I inst A K ha z
  have hh := ha.map R.read (R.lift_le _)
  have he : (K:ℝ)*(c*m*(c*D)) = c*m*((↑(c*K):ℝ)*D) := by push_cast;ring
  rw [he]
  apply Light.cover (R.menu z) (R.menu_pos z) (by exact_mod_cast hc) hb
    (by exact_mod_cast R.menu_le z) _ (fun u _ => h hh u)
  intro w
  unfold traffic
  refine ⟨by positivity,?_⟩
  rw [sum_comm (s:=R.menu z),mul_sum]
  apply sum_le_sum
  intro i _
  exact_mod_cast R.cover (A i) (f (w i)) z

omit [Fintype W] in
lemma Lace.shift (U : Finset W) (hn : U.Nonempty) (hu : U.card ≤ k) (hb : 0 < b)
    (h : Lace Y f b D) : Lace Y (fun w => spreadBy U (f w)) (k*b) (k*D) := by
  intro I inst A K ha z
  rw [mul_left_comm (↑K:ℝ),← one_mul (k:ℝ)]
  apply Light.cover U hn zero_lt_one hb (by exact_mod_cast hu)
    (fun u => traffic A f (z-u)) (fun u _ => h ha (z-u))
  intro w
  unfold traffic
  rw [one_mul,sum_comm (s:=U)]
  refine ⟨by positivity,?_⟩
  apply sum_le_sum
  intro i _
  exact_mod_cast mixed_spread (A i) (f (w i)) U z

lemma Lace.sail (R : Bridge V W c m k) (hc : 0 < c) (hm : 0 < m) (hb : 0 < b)
    (h : Lace (X.image R.read) f b D) :
    Lace X (fun w => R.ship (f w)) (k*(c*m*b)) (k*(c*m*(c*D))) :=
  Lace.shift R.shifts ⟨_,R.zero⟩ R.small (by positivity) (h.code R.toCodec hc hb)

end Erdos749.Dune
