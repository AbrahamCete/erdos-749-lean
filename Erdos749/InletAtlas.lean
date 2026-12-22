import Erdos749.InletRate

/-! The initial affine compression and the independent compatible
patches use different randomness. Nothing in the input history is
required to belong to a polynomial model. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

variable {r s : ZMod P}

variable {F : ℕ → Finset (ZMod P)}
open Erdos749.Trellis
open Erdos749.Beacon Real
variable {b B : ℝ} {M : Finset (Finset (ZMod P))}

def atlas (Y : Finset ℕ) (K : ℕ) [NeZero K] (a : ZMod P × ZMod P) :=
  univ.image fun i : ZMod K => trayLow Y a i

lemma inside (Y : Finset ℕ) (a : ZMod P × ZMod P) (i : ZMod K) :
    trayLow Y a i ∈ atlas Y K a := mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma atlas_card (Y : Finset ℕ) (a : ZMod P × ZMod P) (K : ℕ) [NeZero K] :
    #(atlas Y K a) ≤ K := card_image_le.trans (by simp [ZMod.card])

lemma choose_atlas (P K : ℕ) [Fact P.Prime] [NeZero K]
    (hy : ∀ y ∈ Y, y < P*K) (hh : #Y ≤ u) (hu : u ≤ P) (hk : 2*K^2 ≤ u)
    (ht : 2*u ≤ K*2^n) :
    ∃ a : ZMod P × ZMod P, ∀ T ∈ atlas Y K a, #T ≤ 2^n := by
  obtain ⟨a,ha⟩ := balance P K hy hh hu hk
  refine ⟨a,?_⟩
  intro T hT
  obtain ⟨i,_,rfl⟩ := mem_image.mp hT
  exact card_image_le.trans (Nat.le_of_mul_le_mul_left ((ha i).trans ht) (NeZero.pos _))

omit [Fact P.Prime] in
lemma demand_le {V : Type} {T : Finset V} (ht : #T ≤ 2^n)
    (hm : k+2*j ≤ m/5000) (hn : n+(k+2*j) ≤ m) :
    demand m T ≤ 1/(2:ℝ)^(k+2*j) := by
  refine max_le ?_ ?_
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast Reed.Power.mul ht (le_refl (2^(k+2*j))) hn

lemma sized (h : ∀ T ∈ atlas Y K a, #T ≤ 2^n) (hk : K ≤ 2^(m/14)) (hn : n ≤ m) :
    Sized m (atlas Y K a) ∅ := by
  refine ⟨(atlas_card ..).trans hk,by simp,fun T ht =>
    Reed.Power.relax (h T ht) (by omega),by simp⟩

end Erdos749.Inlet
