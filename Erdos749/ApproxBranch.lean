import Erdos749.Slopes

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

variable {L : Finset ℕ} {R n r : ℕ} {Z : ℕ → Finset ℕ} {E M θ ε δ : ℝ}

/-!
A one-step cover by affine copies with a bounded menu of shifts and
slopes from a fixed finite set, multiplied by a common factor. Common
factors and shifts may vary arbitrarily with time. Errors are measured
in points, not in representations.
-/

def copies (L : Finset ℕ) (m : ℕ) (F : Finset ℕ) :=
  (L*F).image (m * ·)

lemma copies_size (L : Finset ℕ) (m : ℕ) (F : Finset ℕ) :
    (copies L m F).card ≤ L.card*F.card := card_image_le.trans card_mul_le

def Step (Z : ℕ → Finset ℕ) (L : Finset ℕ) (R : ℕ) (E : ℝ) (j : ℕ) :=
  ∃ (m : ℕ) (U H : Finset ℕ), U.card ≤ R ∧ (H.card:ℝ) ≤ E ∧
    Z (j+1) ⊆ (copies L m (Z j) + U) ∪ H

lemma Step.mono {E' : ℝ} (h : Step Z L R E n) (he : E ≤ E') : Step Z L R E' n := by
  obtain ⟨m,U,H,hu,hh,hc⟩ := h
  exact ⟨m,U,H,hu,hh.trans he,hc⟩

lemma copy_step {X Y U V H J : Finset ℕ} {m t : ℕ}
    (h : Y ⊆ (copies (L^r) m X + U) ∪ H) :
    (copies L t Y + V) ∪ J ⊆
      (copies (L^(r+1)) (t*m) X + (copies L t U + V)) ∪ ((copies L t H + V) ∪ J) := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨a,ha,v,hv,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    obtain ⟨l,hl,y,hy,rfl⟩ := Finset.mem_mul.mp ha'
    rcases mem_union.mp (h hy) with hy'|hy'
    · obtain ⟨b,hb,u,hu,rfl⟩ := Finset.mem_add.mp hy'
      obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
      obtain ⟨d,hd,z,hz,rfl⟩ := Finset.mem_mul.mp hb'
      have hld : l*d ∈ L^(r+1) := by
        rw [pow_succ']
        exact Finset.mem_mul.mpr ⟨l,hl,d,hd,rfl⟩
      exact mem_union_left _ (Finset.mem_add.mpr
        ⟨_,mem_image_of_mem _ (Finset.mem_mul.mpr ⟨_,hld,z,hz,rfl⟩),_,
          Finset.mem_add.mpr ⟨_,mem_image_of_mem _ (Finset.mem_mul.mpr ⟨l,hl,u,hu,rfl⟩),
            v,hv,rfl⟩,by ring⟩)
    · exact mem_union_right _ (mem_union_left _ (Finset.mem_add.mpr
        ⟨_,mem_image_of_mem _ (Finset.mem_mul.mpr ⟨l,hl,y,hy',rfl⟩),v,hv,rfl⟩))
  · exact mem_union_right _ (mem_union_right _ hx)

lemma copy_count {V : Finset ℕ} (X : Finset ℕ) (m : ℕ) (hv : V.card ≤ R) :
    (copies L m X + V).card ≤ (L.card*R)*X.card := by
  rw [mul_right_comm _ R]
  exact card_add_le.trans (Nat.mul_le_mul (copies_size _ _ _) hv)

lemma error_count {V H J : Finset ℕ} {m : ℕ}
    (he : 0 ≤ E) (hv : V.card ≤ R) (hj : (J.card:ℝ) ≤ E)
    (hh : (H.card:ℝ) ≤ ((L.card*R:ℝ)+1)^r * E) :
    (((copies L m H + V) ∪ J).card:ℝ) ≤ ((L.card*R:ℝ)+1)^(r+1)*E := by
  have ht : (((copies L m H + V) ∪ J).card:ℝ) ≤ L.card*(R:ℝ)*H.card+J.card := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (copy_count H m hv) J.card)
  refine ht.trans ?_
  rw [pow_succ',add_mul,add_mul,one_mul,mul_assoc ((L.card:ℝ)*R)]
  have h₁ : E ≤ ((L.card*R:ℝ)+1)^r * E :=
    le_mul_of_one_le_left he (one_le_pow₀ (by simp; positivity))
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) (hj.trans h₁)

lemma affine_chain (he : 0 ≤ E) (h : ∀ j, n ≤ j → j < n+r → Step Z L R E j) :
    ∃ (m : ℕ) (U H : Finset ℕ),
      U.card ≤ (L.card*R)^r ∧ (H.card:ℝ) ≤ ((L.card*R:ℝ)+1)^r * E ∧
      Z (n+r) ⊆ (copies (L^r) m (Z n) + U) ∪ H := by
  induction r with
  | zero =>
    refine ⟨1,{0},∅,by simp,by simpa using he,?_⟩
    simp [copies]
    exact fun x hx => Finset.mem_add.mpr ⟨x,hx,0,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨m,U,H,hu,hh,hc⟩ := ih (fun j hj hj' => h j hj (by omega))
    obtain ⟨t,V,J,hv,hj,ht⟩ := h (n+r) (by omega) (by omega)
    refine ⟨t*m,copies L t U+V,(copies L t H+V) ∪ J,?_,
      error_count he hv hj hh,ht.trans (copy_step hc)⟩
    rw [pow_succ']
    exact (copy_count U t hv).trans (Nat.mul_le_mul_left _ hu)

end Erdos749.Projection
