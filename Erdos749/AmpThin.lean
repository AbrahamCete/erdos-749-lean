import Erdos749.AmpWaves
import Erdos749.LabelPruning

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Amp

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {K t J : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}

/-! A bounded number of global Sidon colours rules out even
positive logarithmic density, despite the large prescribed peaks. -/

lemma colour_coded (h : ∀ n, ways F F n ≤ 2) : Label.coded F 1 1 := by
  refine ⟨Unit,ℤ,{()},fun _ n => n,card_singleton _,?_⟩
  apply Label.product (B := fun _ => (fun n : ℕ => (n:ℤ)) '' (F : Set ℕ))
  · intro x _ y _ he
    exact Int.ofNat_inj.mp (he () (mem_singleton_self _))
  · intro _ _ x _ y _ z _ w _ he
    change (x:ℤ)+y=(z:ℤ)+w
    exact_mod_cast he
  · exact fun _ _ => Label.two_sidon h
  · exact fun _ _ x hx => ⟨x,hx,rfl⟩

lemma codes (hb : coloured B K) : Label.localCodes B 1 1 (2*K) := by
  obtain ⟨C,hc,h⟩ := hb
  intro N
  let L := fun i => box (C i) N
  refine ⟨(inks K).image L,card_image_le.trans (ink_card K).le,?_,?_⟩
  · intro x hx
    obtain ⟨hl,hu⟩ := mem_box.mp hx
    obtain ⟨i,hi,he⟩ := h x hu
    exact mem_biUnion.mpr ⟨L i,mem_image_of_mem L hi,mem_box.mpr ⟨hl,he⟩⟩
  · intro F hF
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hF
    exact colour_coded (Fourth.subset_cap (hc i hi) (fun _ hx => (mem_box.mp hx).2))

theorem zero (hb : coloured B K) :
    upperLogDensity (B+B) = 0 ∧ (B+B).lowerDensity = 0 :=
  ⟨Label.log_zero (codes hb),Label.lower_zero (codes hb)⟩

end Erdos749.Trap.Amp
