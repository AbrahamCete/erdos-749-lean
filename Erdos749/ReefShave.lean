import Erdos749.ReefPin

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

def clipTo (R : ℕ) (X : Finset ℕ) := X.image fun x => x % R

variable {X Y : Finset ℕ}
lemma clip_mem : a ∈ clipTo R X ↔ ∃ x ∈ X, x%R=a := mem_image

lemma clip_sits (hr : 0 < R) (X : Finset ℕ) : Sits R (clipTo R X) := by
  intro a ha
  obtain ⟨x,_,rfl⟩ := clip_mem.mp ha
  exact Nat.mod_lt _ hr

lemma clip_card (h : Separate R X) : (clipTo R X).card = X.card := by
  exact card_image_of_injOn fun _ hx _ hy he => h _ hx _ hy he

lemma Calm.clip (h : Calm R X Y B) : Calm R (clipTo R X) Y B := by
  intro T
  have incl : receipts R (clipTo R X) Y T ⊆
      (receipts R X Y T).image (fun z => (z.1%R,z.2)) := by
    rintro ⟨a,b⟩ hz
    obtain ⟨⟨ha,hb⟩,he⟩ := receipts_mem.mp hz
    change a+b ≡ _ [MOD _] at he
    obtain ⟨x,hx,h⟩ := clip_mem.mp ha
    change x%R = a at h
    subst a
    exact mem_image.mpr ⟨(x,b),receipts_mem.mpr ⟨⟨hx,hb⟩,
      ((Nat.mod_modEq x R).symm.add_right _).trans he⟩,rfl⟩
  exact (card_le_card incl).trans (card_image_le.trans (h T))

lemma Rich.weaken (h : Rich R X B) (h' : B ≤ K) : Rich R X K :=
  h.trans (Nat.mul_le_mul_left _ h')

structure Sound (R : ℕ) (X : Finset ℕ) (B : ℕ) : Prop where
  positive : 0 < R
  separate : Separate R X
  rich : Rich R X B
  calm : Calm R X X B

lemma Sound.stack (h : Sound R X B) (g : Sound M Y K) :
    Sound (R*M) (Reef.stack R X Y) (B*K) :=
  ⟨Nat.mul_pos h.positive g.positive,stack_separate h.positive h.separate g.separate,
    rich_stack h.positive h.separate h.rich g.rich,Calm.stack h.positive h.calm g.calm⟩

lemma Sound.clip (h : Sound R X B) : Sound R (clipTo R X) B :=
  ⟨h.positive,Separate.of_sits (clip_sits h.positive _),
    by rw [Rich,clip_card h.separate]; exact h.rich,h.calm.clip.swap.clip⟩

lemma Sound.weaken (h : Sound R X B) (hb : B ≤ K) : Sound R X K :=
  ⟨h.positive,h.separate,h.rich.weaken hb,h.calm.weaken hb⟩

lemma sound_zero : Sound 1 {0} 1 := by
  refine ⟨by decide,Separate.of_sits (by simp [Sits]),by simp [Rich],?_⟩
  intro T; exact le_trans (card_filter_le ..) (by simp)

end Erdos749.Reef
