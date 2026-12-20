import Erdos749.TrellisCodec
import Erdos749.TrellisDigits

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open Function
variable {p d N q x y : ℕ}

variable {W : Type} [AddCommGroup W] [NeZero p] [NeZero N]
  [Module (ZMod p) W]

def versions (p d : ℕ) (t : ZMod N) : Finset (Vec (ZMod p) d) :=
  univ.image fun c : Bool × (Fin d → Bool) =>
    digits p d (t.val + c.1.toNat * N) - fun i => ((c.2 i).toNat : ZMod p)

lemma has_version (a b : ZMod N) :
    decode p d a + decode p d b ∈ versions p d (a+b) := by
  obtain ⟨w, hw⟩ := word_wrap a b
  obtain ⟨c, hc⟩ := digit_carry (p := p) a.val b.val d
  rw [hw] at hc
  exact mem_image.mpr ⟨(w,c), mem_univ _, hc.symm⟩

omit [NeZero N] [NeZero p] in
lemma versions_card (t : ZMod N) : (versions p d t).card ≤ 2*2^d := by
  unfold versions
  refine card_image_le.trans ?_
  simp

lemma codec (hn : p^d ≤ N) (hq : N ≤ q*p^d)
    (e : Vec (ZMod p) d ≃ₗ[ZMod p] W) :
    Nonempty (Codec (ZMod N) W q (2*2^d)) := by
  obtain ⟨f,hf⟩ := (e.surjective.comp (decode_onto hn)).hasRightInverse
  refine ⟨{read := e ∘ decode p d, write := f, correct := hf,
           menu := fun t => (versions p d t).image e,
           carry := ?_, menu_le := ?_, lift_le := ?_}⟩
  · intro a b
    simp only [comp_apply, ← map_add]
    exact mem_image_of_mem _ (has_version a b)
  · intro t
    exact card_image_le.trans (versions_card _)
  · intro T w
    refine le_trans ?_ (decode_fibre hq (e.symm w))
    apply card_le_card
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    exact e.injective (by rw [e.apply_symm_apply]; exact (mem_cell.mp hx).2)

omit [NeZero p] in
theorem deck_codec [Fact p.Prime] (hn : p^5000 ≤ N) (hq : N ≤ q*p^5000) :
    Nonempty (Codec (ZMod N) (Deck (ZMod p)) q (2*2^5000)) := by
  apply codec hn hq
  apply LinearEquiv.ofFinrankEq
  simp [Deck, Top, Plane, Vec, Module.finrank_prod]

end Erdos749.Trellis
