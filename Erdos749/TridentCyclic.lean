import Erdos749.TridentBridge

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


variable {N : ℕ}

def errors (p d N : ℕ) := univ.image fun u : Bool × (Fin d → Bool) × (Fin d → Bool) =>
  digits p d (u.1.toNat*N) + (fun i => ((u.2.1 i).toNat : ZMod p)) -
    (fun i => ((u.2.2 i).toNat : ZMod p))

def batches (d : ℕ) := 2*(2^d*2^d)
def shifts (d c : ℕ) := batches d * batches d * c + 1

lemma errors_size (p d N : ℕ) : (errors p d N).card ≤ batches d :=
  card_image_le.trans (by simp [batches])

variable [NeZero p] [NeZero N]

lemma errors_mem (x y : ZMod N) :
    decode p d x + decode p d y - decode p d (x+y) ∈ errors p d N := by
  obtain ⟨w,hw⟩ := word_wrap x y
  obtain ⟨b,hb⟩ := digit_carry (p:=p) x.val y.val d
  obtain ⟨a,ha⟩ := digit_carry (p:=p) (x+y).val (w.toNat*N) d
  rw [hw,eq_add_of_sub_eq' ha.symm] at hb
  refine mem_image.mpr ⟨(w,a,b),mem_univ _,?_⟩
  simp only [decode,hb]
  abel

variable {W : Type} [AddCommGroup W] [Module (ZMod p) W]

lemma cyclic (hn : p^d ≤ N) (hq : N ≤ c*p^d)
    (e : Vec (ZMod p) d ≃ₗ[ZMod p] W) :
    Nonempty (Bridge (ZMod N) W c (2*2^d) (shifts d c)) := by
  obtain ⟨f,hf⟩ := (e.surjective.comp (decode_onto hn)).hasRightInverse
  let R : Codec (ZMod N) W c (2*2^d) := {
    read := e ∘ decode p d
    write := f
    correct := hf
    menu := fun t => (versions p d t).image e
    carry := fun a b => by
      simp only [comp_apply,← map_add]
      exact mem_image_of_mem _ (has_version a b)
    menu_le := fun _ => card_image_le.trans (versions_card _)
    lift_le := fun T w => by
      refine le_trans ?_ (decode_fibre hq (e.symm w))
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,e.injective
        (by rw [e.apply_symm_apply];exact (mem_cell.mp hx).2)⟩ }
  apply bridge R ((errors p d N).image e) (card_image_le.trans (errors_size ..))
  intro x y
  exact mem_image.mpr ⟨_,errors_mem x y,by simp only [R,comp_apply,map_add,map_sub]⟩

set_option synthInstance.maxSize 512 in
omit [NeZero p] in
lemma house_bridge [Fact p.Prime] (hn : p^5000 ≤ N) (hq : N ≤ c*p^5000) :
    Nonempty (Bridge (ZMod N) (House p) c (2*2^5000) (shifts 5000 c)) := by
  apply cyclic hn hq
  apply LinearEquiv.ofFinrankEq
  simp [House,Tower,Hall,Box,Pt,Vec,Module.finrank_prod,Module.finrank_pi_fintype]

end Erdos749.Trident
