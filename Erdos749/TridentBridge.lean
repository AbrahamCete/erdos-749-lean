import Erdos749.TridentShade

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


variable {V W Ω : Type} [AddCommGroup V] [AddCommGroup W]
  {s : Finset V} {D E : Finset W}

structure Bridge (V W : Type) [AddCommGroup V] [AddCommGroup W] (c m k : ℕ)
    extends Codec V W c m where
  shifts : Finset V
  small : shifts.card ≤ k
  zero : 0 ∈ shifts
  fix : ∀ x y z, read x + read y = read z → z-(x+y) ∈ shifts

lemma bridge [Fintype V] (R : Codec V W c m) (L : Finset W) (hL : L.card ≤ q)
    (h : ∀ x y, R.read x + R.read y - R.read (x+y) ∈ L) :
    Nonempty (Bridge V W c m (q*q*c+1)) := by
  let T (u : W × W) := cell univ R.read (u.1+u.2)
  let A := (L ×ˢ L).biUnion T
  have hh : A.card ≤ q*q*c := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ c (fun _ _ => R.lift_le ..)).trans
    rw [smul_eq_mul,card_product]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hL hL)
  refine ⟨⟨R,insert 0 A,(card_insert_le ..).trans (Nat.succ_le_succ hh),
    mem_insert_self ..,?_⟩⟩
  intro x y z he
  let v := z-(x+y)
  apply mem_insert_of_mem
  apply mem_biUnion.mpr
  refine ⟨(R.read (x+y)+R.read v-R.read (x+y+v),R.read x+R.read y-R.read (x+y)),
    mem_product.mpr ⟨h (x+y) v,h x y⟩,mem_cell.mpr ⟨mem_univ _,?_⟩⟩
  change R.read v = (R.read (x+y)+R.read v-R.read (x+y+v))+(R.read x+R.read y-R.read (x+y))
  rw [show x+y+v=z from add_sub_cancel .., he]
  abel

namespace Bridge
variable (R : Bridge V W c m k)

def ship (D : Finset W) := spreadBy R.shifts (R.code D)

lemma complete (h : Covers D E) : Covers (R.ship D) (R.ship E) := by
  intro z
  obtain ⟨x,hx,y,hy,he⟩ := h (R.read z)
  have hh := R.fix (R.write x) (R.write y) z (by rw [R.correct,R.correct,he])
  let v := z-(R.write x+R.write y)
  exact ⟨R.write x+v,spread_mem.mpr ⟨v,hh,by rw [add_sub_cancel_right];exact mem_image_of_mem _ hx⟩,
    R.write y,spread_mem.mpr ⟨0,R.zero,by rw [sub_zero];exact mem_image_of_mem _ hy⟩,
    by unfold v;abel⟩

variable [Fintype W]

lemma bound (h : Bound D E r) : Bound (R.ship D) (R.ship E) (k*(k*(c*m*r))) :=
  spread_bound (R.toCodec.bound h) R.small

lemma light [Fintype Ω] {f : Ω → Finset W} {b u : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hm : 0 < m)
    (h : ∀ z, Light (fun w => (mixed (s.image R.read) (f w) z : ℝ)) b u)
    (t : V) : Light (fun w => (mixed s (R.ship (f w)) t : ℝ))
      ((k:ℝ)*(c*m*b)) ((k:ℝ)*(c*m*u)) :=
  spread_light (by positivity) R.small ⟨_,R.zero⟩ (R.toCodec.light hb hc h) t

end Bridge

end Erdos749.Trident
