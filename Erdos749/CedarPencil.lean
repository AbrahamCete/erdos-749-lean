import Erdos749.CedarForms

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! One exceptional set of slopes for every frozen pattern, independent
of both backgrounds and the collection of candidate words. -/

variable {F G J : Finset (Form p)} {A B : Tape p → Tape p} {t' : Tape p}

lemma Joint.solution (hj : Joint q l u A B F G) (ha : α ≠ 0)
    (hm : Mode F J W (signal A B α β t')) (x : Domain p l u) (hx : x.val ∈ W)
    {Y : Type} (w : Y → Domain p l u) (hw : ∀ i, (w i).val ∈ W) (f : F) :
    axis F l u f ^ 2 + slope α β • Cedar.field B F J l u f ∈ along w (flat (axis F l u)) := by
  by_cases h : f.val ∈ J
  · have hh := (hm f.val f.property).1 h
    let C := f.val (signal A B α β t' x.val) / prime p α
    apply along_congr (f:= (fun _ => C) - slope α β •
      (fun z : Domain p l u => f.val (B (t'-z.val)) - f.val (B z.val)))
    · intro i
      unfold C
      have he := hh _ hx _ (hw i)
      simp only [Function.comp_apply] at he
      rw [he]
      simp only [signal,hj.low.add _ f.property,hj.low.scalar _ f.property,
        hj.low.square _ f.property,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.pow_apply,
        axis,Cedar.field,h,↓reduceIte]
      exact slope_cancel ha _ _ _
    · apply le_along
      exact (flat (axis F l u)).sub_mem (constant_flat _ C)
        ((flat _).smul_mem (slope α β) (hj.drift t' _ f.property))
  · have hh := (hm f.val f.property).2 h
    rw [Cedar.field,ite_eq_right h,smul_zero,add_zero]
    apply along_congr (f:=fun _ => (f.val x.val)^2)
    · intro i
      rw [Pi.pow_apply,axis,hh _ hx _ (hw i)]
    · apply le_along; exact constant_flat _ _

def Bound (F J : Finset (Form p)) (l u : Leaf) (A B : Tape p → Tape p)
    (α β : ZMod p) :=
  ∀ (t : Tape p) W, (∀ x ∈ W, Quiet l u x) → Mode F J W (signal A B α β t) →
    (W.image l.take).card ≤ 2^F.card

theorem Joint.pencil (hj : Joint q l u A B F G) (hd : F.card ≤ D) (J : Finset (Form p)) :
    ∃ Z : Finset (Sky p), Z.card ≤ Orchard.toll D ∧ ∀ α β : ZMod p, α ≠ 0 →
      slope α β ∉ Z → Bound F J l u A B α β := by
  have hh : Fintype.card F ≤ D := by simpa
  obtain ⟨Z,hZ,hz⟩ := quadratic (axis F l u) (Cedar.field B F J l u) (hj.field J) hh
  refine ⟨Z,hZ,?_⟩
  intro α β ha he t W hw hm
  rcases W.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  let Y := W.image l.take
  choose v hv hv' using fun i : Y => mem_image.mp i.property
  let w : Y → Domain p l u := fun i => ⟨v i,hw _ (hv i)⟩
  have hsep (i j : Y) (he' : ∀ f, axis F l u f (w i) = axis F l u f (w j)) : i = j := by
    apply Subtype.ext
    rw [← hv' i,← hv' j]
    exact hj.low.distinguish (fun f hf => he' ⟨f,hf⟩)
  have hc := hz _ he w hsep
    (hj.solution ha hm ⟨x,hw _ hx⟩ hx w hv)
  simpa [Y] using hc

def box (D : ℕ) := 2^D * Orchard.toll D

def Locked (l u : Leaf) (A B : Tape p → Tape p) (F : Finset (Form p))
    (α β : ZMod p) := ∀ t W, (∀ x ∈ W, Quiet l u x) →
    (∀ f ∈ F, Fixed W f ∨ Fixed W (f ∘ signal A B α β t)) →
    (W.image l.take).card ≤ 2^F.card

theorem Joint.uniform (hj : Joint q l u A B F G) (hd : F.card ≤ D) :
    ∃ Z : Finset (Sky p), Z.card ≤ box D ∧ ∀ α β : ZMod p, α ≠ 0 →
      slope α β ∉ Z → Locked l u A B F α β := by
  choose Z hc hz using hj.pencil hd
  refine ⟨F.powerset.biUnion Z,?_,?_⟩
  · exact (card_biUnion_le_card_mul _ _ _ (fun j _ => hc j)).trans
      (Nat.mul_le_mul_right _ (by rw [card_powerset];exact Nat.pow_le_pow_right (by decide) hd))
  intro α β ha he t W hw hm
  let J := F.filter fun f => Fixed W (f ∘ signal A B α β t)
  have hj' : J ∈ F.powerset := mem_powerset.mpr (filter_subset _ _)
  apply hz J α β ha (fun h => he (mem_biUnion.mpr ⟨J,hj',h⟩)) t W hw
  intro f hf
  exact ⟨fun h => (mem_filter.mp h).2,fun h => (hm f hf).resolve_right
    (fun e => h (mem_filter.mpr ⟨hf,e⟩))⟩

end Erdos749.Cedar
