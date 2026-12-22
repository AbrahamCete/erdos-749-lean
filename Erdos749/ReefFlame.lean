import Erdos749.ReefQuay

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {X Y S T : Finset ℕ}
def residues (R : ℕ) (X : Finset ℕ) := X.image fun x : ℕ => (↑x : ZMod R)

def Dense (R : ℕ) (X : Finset ℕ) (s : ℕ) :=
  ∀ i, i ∣ R → 2^(s^2)*(i - (residues i X + residues i X).card) ≤ i

lemma res_size (h : Separate R X) : (residues R X).card = X.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  exact h _ hx _ hy ((ZMod.natCast_eq_natCast_iff ..).mp he)

lemma res_val [NeZero R] (X : Finset (ZMod R)) : residues R (repsNat X) = X := by
  simp [residues,repsNat,image_image,Function.comp_def]

lemma res_lift [NeZero R] (h : Sits R X) : repsNat (residues R X) = X := by
  rw [repsNat,residues,image_image]
  exact image_congr (g := id) (fun x hx => ZMod.val_natCast_of_lt (h x hx)) |>.trans
    image_id

lemma res_down [NeZero R] (h : i ∣ R) (X : Finset ℕ) :
    low i (residues R X) = residues i X := by
  rw [low,residues,residues,image_image]
  apply image_congr
  intro x _
  simp only [Function.comp_apply,sectionAt,ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq _ _).of_dvd h)

lemma Calm.cast [NeZero R] (h : Calm R X Y B) :
    Bound (residues R X) (residues R Y) B := by
  intro t
  refine le_trans ?_ (h t.val)
  apply card_le_card_of_surjOn fun p : ℕ × ℕ => (↑p.1 : ZMod R)
  intro x hx
  obtain ⟨hl,hr⟩ := mem_meet.mp hx
  obtain ⟨a,ha,he⟩ := mem_image.mp hl
  obtain ⟨b,hb,hf⟩ := mem_image.mp hr
  refine ⟨(a,b),receipts_mem.mpr ⟨⟨ha,hb⟩,
    (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩,he⟩
  rw [Nat.cast_add,ZMod.natCast_zmod_val]
  change (↑a : ZMod R) + b = t
  rw [he,hf,add_sub_cancel]

lemma cast_calm [NeZero R] (hx : Sits R X) (hy : Sits R Y)
    (h : Bound (residues R X) (residues R Y) B) : Calm R X Y B :=
  calm_of_bound hx hy (fun _ hz => mem_image_of_mem _ hz)
    (fun _ hz => mem_image_of_mem _ hz) h

lemma Sound.influx [NeZero R] (h : Sound R X B) :
    Fintype.card (ZMod R) ≤ (residues R X + residues R X).card * (B*B) := by
  rw [ZMod.card,← mul_assoc]
  have hw := Coral.volume h.calm.cast _ (fun x hx y hy => mem_add.mpr ⟨x,hx,y,hy,rfl⟩)
  rw [res_size h.separate] at hw
  exact h.rich.trans (Nat.mul_le_mul_right _ hw)

end Erdos749.Reef
