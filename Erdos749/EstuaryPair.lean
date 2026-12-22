import Erdos749.EstuaryChoice

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {Ω : Type} [AddCommGroup Ω] {U V : Finset Ω} {z : Ω ≃ Ω}

/-- For a fixed target, a translated arm meets the other translated arm
in at most one pair. This will follow by recovering lower digits first. -/
def Rigid (z : Ω ≃ Ω) (U V : Finset Ω) :=
  ∀ a b x y : Ω, x-a ∈ U → y-a ∈ U → z x-b ∈ V → z y-b ∈ V → x=y

def bank (z : Ω ≃ Ω) (U V : Finset Ω) (a : Ω) : Finset Ω :=
  (U ×ˢ V).image (fun p => z (p.1+a) - p.2)

lemma bank_mem {a b : Ω} : b ∈ bank z U V a ↔ ∃ x, x-a ∈ U ∧ z x-b ∈ V := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    exact ⟨u+a,by simpa using hu,by simpa using hv⟩
  rintro ⟨x,hx,hy⟩
  exact mem_image.mpr ⟨(x-a,z x-b),mem_product.mpr ⟨hx,hy⟩,by simp⟩

lemma Rigid.flip (h : Rigid z U V) : Rigid z.symm V U := by
  intro a b x y hx hy hu hv
  apply z.symm.injective
  exact h b a _ _ hu hv (by simpa) (by simpa)

lemma Rigid.count (h : Rigid z U V) (a : Ω) :
    (bank z U V a).card = U.card * V.card := by
  rw [bank,card_image_of_injOn,card_product]
  intro s hs t ht he
  obtain ⟨hs₁,hs₂⟩ := mem_product.mp hs
  obtain ⟨ht₁,ht₂⟩ := mem_product.mp ht
  change z (s.1+a) - s.2 = z (t.1+a) - t.2 at he
  have hh := h a (z (s.1+a)-s.2) (s.1+a) (t.1+a) (by simpa)
    (by simpa) (by simpa) (by rw [he];simpa)
  rw [hh] at he
  exact Prod.ext (add_right_cancel hh) (by simpa using he)

lemma Rigid.balanced [Fintype Ω] (h : Rigid z U V) :
    Balanced (bank z U V) (U.card*V.card) := by
  refine ⟨h.count,fun b => ?_⟩
  have hh : (univ.filter fun a => b ∈ bank z U V a) = bank z.symm V U b := by
    ext a
    simp only [mem_filter,mem_univ,true_and,bank_mem]
    constructor
    · rintro ⟨x,hx,hy⟩
      exact ⟨z x,hy,by simpa⟩
    rintro ⟨x,hx,hy⟩
    exact ⟨z.symm x,hy,by simpa⟩
  rw [hh,h.flip.count,mul_comm]

end Erdos749.Estuary
