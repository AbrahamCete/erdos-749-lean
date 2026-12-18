import Erdos749.TrapMix

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
A rising pattern is one for which all triples have the longer gap
on the right. The two sides of one sum fiber have opposite orders.
-/

def clean (R : ℕ → Prop) (T : Finset ℕ) :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → ¬ R (z-x)

def falling (T : Finset ℕ) :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → x+z < 2*y

def pattern (R : ℕ → Prop) (T : Finset ℕ) :=
  falling T ∧ clean R T

def oriented (R : ℕ → Prop) (D : Set ℕ) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x < y → y < z → ¬R (z-x) → 2*y < x+z

def rising (D : Set ℕ) := oriented (fun _ => False) D

lemma rising.all (h : rising D) (R : ℕ → Prop) : oriented R D :=
  fun x hx y hy z hz h₁ h₂ _ => h x hx y hy z hz h₁ h₂ id

lemma oriented.mixed (h : oriented R D) (hh : rising A)
    (hc : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → ¬R (z-x)) : compatible D A 2 := by
  apply compatible.of_test
  intro T n ht hn
  by_contra! h'
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz⟩ := sorted_three h'
  have hu := hh x (ht _ hx) y (ht _ hy) z (ht _ hz) hxy hyz id
  obtain ⟨_,h₁⟩ := hn x hx
  obtain ⟨_,h₂⟩ := hn y hy
  obtain ⟨_,h₃⟩ := hn z hz
  have hv := h _ h₃ _ h₂ _ h₁ (by omega) (by omega)
    (by rw [show n-x-(n-z)=z-x by omega]; exact hc _ (ht _ hx) _ (ht _ hy) _ (ht _ hz) hxy hyz)
  omega

lemma rising.cap (h : rising D) : compatible D D 2 :=
  oriented.mixed h h fun _ _ _ _ _ _ _ _ => id

lemma oriented.join (h : oriented R D) (ha : rising A)
    (hl : ∀ x ∈ D, ∀ y ∈ A, x < y ∧ R (y-x)) : oriented R (D ∪ A) := by
  intro x hx y hy z hz hxy hyz hh
  rcases hx with hx|hx
  · rcases hz with hz|hz
    · have h' : y ∈ D := hy.resolve_right fun h => hyz.not_gt (hl _ hz _ h).1
      exact h x hx y h' z hz hxy hyz hh
    · exact (hh (hl _ hx _ hz).2).elim
  · have h' : y ∈ A := hy.resolve_left fun h => hxy.not_gt (hl _ h _ hx).1
    have h'' : z ∈ A := hz.resolve_left fun h => hyz.not_gt (hl _ h _ h').1
    exact ha x hx y h' z h'' hxy hyz id

def reflected (T : Finset ℕ) (n : ℕ) := T.image fun x => n-x

lemma reflected_rises (h : pattern R T) (ht : ∀ x ∈ T, x ≤ n) : rising (reflected T n) := by
  intro x hx y hy z hz h₁ h₂ _
  obtain ⟨x,hX,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hY,rfl⟩ := mem_image.mp hy
  obtain ⟨z,hZ,rfl⟩ := mem_image.mp hz
  have := ht _ hX
  have := ht _ hY
  have := ht _ hZ
  have := h.1 _ hZ _ hY _ hX (by omega) (by omega)
  omega

lemma oriented.reflect (h : oriented R D) (hh : pattern R T) (ht : ∀ x ∈ T, x ≤ n) :
    compatible D (reflected T n) 2 := by
  refine h.mixed (reflected_rises hh ht) ?_
  intro x hx y hy z hz hxy hyz
  obtain ⟨x,hX,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hY,rfl⟩ := mem_image.mp hy
  obtain ⟨z,hZ,rfl⟩ := mem_image.mp hz
  have := ht _ hX
  have := ht _ hY
  have := ht _ hZ
  rw [show n-z-(n-x)=x-z by omega]
  exact hh.2 z hZ y hY x hX (by omega) (by omega)

end Erdos749.Trap
