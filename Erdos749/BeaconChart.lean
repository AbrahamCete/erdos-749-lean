import Erdos749.BeaconPrism

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Beacon
open Trellis Trident
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable [NeZero p] [NeZero N] {W : Type} [AddCommGroup W] [Module (ZMod p) W]

lemma chart (hn : p^d ≤ N) (hq : N ≤ c*p^d)
    (e : Vec (ZMod p) d ≃ₗ[ZMod p] W) :
    ∃ R : Codec (ZMod N) W c (2*2^d), R.read = e ∘ decode p d := by
  obtain ⟨f,hf⟩ := (e.surjective.comp (decode_onto hn)).hasRightInverse
  let R : Codec (ZMod N) W c (2*2^d) := {
    read := e ∘ decode p d
    write := f
    correct := hf
    menu := fun t => (versions p d t).image e
    carry := fun a b => by
      simp only [Function.comp_apply,← map_add]
      exact mem_image_of_mem _ (has_version a b)
    menu_le := fun _ => card_image_le.trans (versions_card _)
    lift_le := fun T w => by
      refine le_trans ?_ (decode_fibre hq (e.symm w))
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,e.injective
        (by rw [e.apply_symm_apply];exact (mem_cell.mp hx).2)⟩ }
  exact ⟨R,rfl⟩

omit [NeZero p] [NeZero N] in
lemma faithful {V U : Type} [AddCommGroup V] [AddCommGroup U]
    (R : Codec V U c m) (A : Finset U) : Set.InjOn R.read ↑(R.code A) := by
  intro x hx y hy he
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  rw [R.correct,R.correct] at he
  exact congrArg R.write he

lemma sole (e : Vec (ZMod p) d ≃ₗ[ZMod p] W)
    (R : Codec (ZMod N) W c m) (hr : R.read = e ∘ decode p d)
    {A B : Finset W} (h : Bound A B 1) :
    Bound (slice p d (R.code A)) (slice p d (R.code B)) 1 := by
  intro z
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_meet.mp hx
  obtain ⟨hy,hy'⟩ := mem_meet.mp hy
  have he : R.read x + R.read (z-x) = R.read y + R.read (z-y) := by
    have hh := hue_exact (show x+(z-x) = y+(z-y) by abel) (slice_hue hx hy) (slice_hue hx' hy')
    simp only [hr,Function.comp_apply,← map_add,hh]
  let t := R.read x + R.read (z-x)
  have hy₀ : R.read y ∈ Trellis.meet A B t := mem_meet.mpr
    ⟨R.mem_code (slice_sub p d _ hy),by
      unfold t
      rw [he,add_sub_cancel_left]
      exact R.mem_code (slice_sub p d _ hy')⟩
  have hx₀ : R.read x ∈ Trellis.meet A B t := mem_meet.mpr
    ⟨R.mem_code (slice_sub p d _ hx),by
      unfold t
      rw [add_sub_cancel_left]
      exact R.mem_code (slice_sub p d _ hx')⟩
  have eq := card_le_one.mp (h t) _ hx₀ _ hy₀
  exact faithful R A (slice_sub p d _ hx) (slice_sub p d _ hy) eq

end Erdos749.Beacon
