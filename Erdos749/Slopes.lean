import Erdos749.BranchDigit

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

/-!
Multiple slopes. Although the shifts can branch exponentially, products
of r slopes from a fixed finite set take only polynomially many values.
-/

variable {L : Finset ℕ} {x r : ℕ}

lemma slope_choices (L : Finset ℕ) (x r : ℕ) :
    (insert x L)^r ⊆ (range (r+1)).biUnion fun i =>
      (L^(r-i)).image (x^i * ·) := by
  induction r with
  | zero =>
    intro y hy
    simp only [pow_zero] at hy
    exact mem_biUnion.mpr ⟨0,by simp,mem_image.mpr ⟨y,by simpa using hy,by simp⟩⟩
  | succ r ih =>
    rw [pow_succ']
    intro y hy
    obtain ⟨z,hz,w,hw,rfl⟩ := Finset.mem_mul.mp hy
    obtain ⟨i,hi,hui⟩ := mem_biUnion.mp (ih hw)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hui
    have := mem_range.mp hi
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_biUnion.mpr ⟨i+1,mem_range.mpr (by omega),mem_image.mpr
        ⟨u,by simpa using hu,by rw [pow_succ',mul_assoc]⟩⟩
    · have he : z*u ∈ L^(r+1-i) := by
        rw [show r+1-i=r-i+1 by omega,pow_succ']
        exact Finset.mem_mul.mpr ⟨z,hz,u,hu,rfl⟩
      exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_image.mpr
        ⟨z*u,he,by ring⟩⟩

lemma slope_bound (L : Finset ℕ) (r : ℕ) : (L^r).card ≤ (r+1)^L.card := by
  induction L using Finset.induction_on generalizing r with
  | empty => cases r <;> simp [pow_succ']
  | @insert x L hx ih =>
    apply (card_le_card (slope_choices L x r)).trans
    rw [card_insert_of_notMem hx,pow_succ']
    nth_rw 2 [← card_range (r+1)]
    apply card_biUnion_le_card_mul
    intro i _
    exact card_image_le.trans ((ih (r-i)).trans (Nat.pow_le_pow_left (by omega) _))

lemma slope_saving {θ ε : ℝ} (hθ : 1 < θ) (he : 0 < ε) (L : Finset ℕ) :
    ∃ r : ℕ, 0 < r ∧ ((L^r).card : ℝ) ≤ ε * θ^r := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt L.card hθ).const_mul
    ((2:ℝ)^L.card)
  rw [mul_zero] at ht
  obtain ⟨r,h,hp⟩ := ((ht.eventually (gt_mem_nhds he)).and
    (eventually_gt_atTop 0)).exists
  have hu : (r:ℝ)+1 ≤ 2*r := by
    have h₀ : (1:ℝ) ≤ r := by exact_mod_cast hp
    linarith
  refine ⟨r,hp,?_⟩
  calc
    _ ≤ ((r:ℝ)+1)^L.card := by exact_mod_cast slope_bound L r
    _ ≤ (2*(r:ℝ))^L.card := pow_le_pow_left₀ (by positivity) hu _
    _ ≤ _ := by
      rw [mul_pow]
      rw [← mul_div_assoc] at h
      exact (div_lt_iff₀ (pow_pos (by linarith : 0 < θ) r)).mp h |>.le

end Erdos749.Projection
