import Erdos749.BeaconChart
import Erdos749.BeaconGroup

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Beacon
open Trellis Trident
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {V W Ω : Type} [AddCommGroup V] [AddCommGroup W]
  {s : Finset V} {D E : Finset W}

lemma extend {q : ℕ} [Fintype V] (R : Codec V W c m) (L : Finset W) (hL : L.card ≤ q)
    (h : ∀ x y, R.read x + R.read y - R.read (x+y) ∈ L) :
    ∃ R' : Bridge V W c m (q*q*c+1), R'.toCodec = R := by
  let T (u : W × W) := cell univ R.read (u.1+u.2)
  let A := (L ×ˢ L).biUnion T
  have hh : A.card ≤ q*q*c := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ c (fun _ _ => R.lift_le ..)).trans
    rw [smul_eq_mul,card_product]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hL hL)
  refine ⟨⟨R,insert 0 A,(card_insert_le ..).trans (Nat.succ_le_succ hh),
    mem_insert_self ..,?_⟩,rfl⟩
  intro x y z he
  let v := z-(x+y)
  apply mem_insert_of_mem
  apply mem_biUnion.mpr
  refine ⟨(R.read (x+y)+R.read v-R.read (x+y+v),R.read x+R.read y-R.read (x+y)),
    mem_product.mpr ⟨h (x+y) v,h x y⟩,mem_cell.mpr ⟨mem_univ _,?_⟩⟩
  change R.read v = (R.read (x+y)+R.read v-R.read (x+y+v))+(R.read x+R.read y-R.read (x+y))
  rw [show x+y+v=z from add_sub_cancel .., he]
  abel


lemma code_size (R : Codec V W c m) (A : Finset W) : (R.code A).card = A.card :=
  card_image_of_injective A R.correct.injective

lemma code_ship (R : Bridge V W c m k) (h : D ⊆ E) : R.code D ⊆ R.ship E := by
  intro x hx
  exact spread_mem.mpr ⟨0,R.zero,by rw [sub_zero]; exact image_subset_image h hx⟩

set_option synthInstance.maxSize 512
set_option exponentiation.threshold 11000

variable [NeZero N]

lemma garage_of [NeZero p] [Module (ZMod p) W]
    (e : Vec (ZMod p) d ≃ₗ[ZMod p] W) (hn : p^d ≤ N) (hq : N ≤ c*p^d) :
    ∃ R : Bridge (ZMod N) W c (2*2^d) (shifts d c),
      ∀ A B, Bound A B 1 → Bound (slice p d (R.code A)) (slice p d (R.code B)) 1 := by
  obtain ⟨R,hR⟩ := chart hn hq e
  have hh : ∀ x y, R.read x + R.read y - R.read (x+y) ∈ (errors p d N).image e :=
    fun x y => mem_image.mpr ⟨_,errors_mem (p:=p) (d:=d) x y,
      by simp only [hR,Function.comp_apply,map_add,map_sub]⟩
  obtain ⟨R',hr⟩ := extend R _ (card_image_le.trans (errors_size ..)) hh
  exact ⟨R',fun _ _ h => sole e R'.toCodec (by rw [hr,hR]) h⟩

lemma garage [Fact p.Prime] (hn : p^5000 ≤ N) (hq : N ≤ c*p^5000) :
    ∃ R : Bridge (ZMod N) (House p) c (2*2^5000) (shifts 5000 c),
      ∀ A B, Bound A B 1 → Bound (slice p 5000 (R.code A)) (slice p 5000 (R.code B)) 1 := by
  let e : Vec (ZMod p) 5000 ≃ₗ[ZMod p] House p := by
    apply LinearEquiv.ofFinrankEq
    simp [House,Tower,Hall,Box,Pt,Vec,Module.finrank_prod,Module.finrank_pi_fintype]
  exact garage_of e hn hq

end Erdos749.Beacon
