import Erdos749.SoundExpanse

/-! For a distant test there is no need to compress a whole table
of rotations. Even four individual entries per label pair fit. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}

def edge (u k : ℕ) := if k=1 then u else u-4*k

def early (u k : ℕ) := range (edge u k + 1)

def smallChart (I : Type) (z : ℕ) : Chart I := fun _ _ => z

def Single (i j : I) (u k n : ℕ) (S : WordSet I) :=
  ∀ r < 2^(u+8), ∀ t < 2^(u+8), ∀ z < 2^(u+8), ∀ o < 2^(u+8),
    Budget S {i,j} u r t (smallChart I z) (smallChart I o) (early u k) n

def Separate (L : Finset I) (h n : ℕ) (k : ℕ → ℕ) (S : WordSet I) :=
  ∀ u ≤ h, ∀ i ∈ L, ∀ j ∈ L, Single i j u (k u) n S

abbrev Four (m : ℕ) := Fin m × Fin m × Fin m × Fin m

theorem single_book (hu : u ≤ h) (hi : i ∈ L) (hj : j ∈ L)
    (hk : 0 < k) (hg : k=1 ∨ 4*k ≤ u)
    (hn : ∀ m ≤ 2, fare (credit e u) (amp e) m k ≤ n) :
    Safe (toss L (amp e) h) (Single i j u k n) (exp (- (margin e:ℝ))) := by
  let W := Four (2^(u+8))
  let C (x : W) (S : WordSet I) := Budget S {i,j} u x.1 x.2.1
    (smallChart I x.2.2.1) (smallChart I x.2.2.2) (early u k) n
  have hc : Fintype.card W ≤ 2^(4*(u+8)) := by
    simp only [W,Four,Fintype.card_prod,Fintype.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw : ∀ v ∈ early u k, v ≤ edge u k :=
    fun _ hv => Nat.lt_succ_iff.mp (mem_range.mp hv)
  have hf : k=1 ∧ edge u k=u ∨ edge u k+4*k ≤ u := by unfold edge; split <;> omega
  have hl : ({i,j} : Finset I) ⊆ L := insert_subset hi (singleton_subset_iff.mpr hj)
  have h₀ : ∀ x, Safe (toss L (amp e) h) (C x) (exp (-(credit e u:ℝ))) := by
    intro x
    apply (plot_far hu hl hk hw hf (amp e) (credit e u) x.1 x.2.1
      (smallChart I x.2.2.1) (smallChart I x.2.2.2)).weaken
    exact fun _ _ hs => le_trans hs (hn _ card_le_two)
  apply (Safe.finish hc (le_rfl : 4*(u+8) + margin e ≤ credit e u) h₀).weaken
  intro S _ hs r hr t ht z hz o ho
  exact hs (⟨r,hr⟩,⟨t,ht⟩,⟨z,hz⟩,⟨o,ho⟩)

namespace Canvas
variable (c : Canvas L e h)
include c

theorem singles : Safe (toss L (amp e) h) (Separate L h (soloPrice e) (arm e)) (exp (-8)) := by
  apply c.combine (P:=fun u i j => Single i j u (arm e u) (soloPrice e))
  intro u hu i hi j hj
  apply single_book hu hi hj (arm_pos ..) _ (fun n => solo_bill c.start (hu.trans c.high))
  unfold arm
  split <;> omega

theorem suffixes :
    Safe (toss L (amp e) h) (Separate L h (tailPrice e) (tailArm e)) (exp (-8)) := by
  apply c.combine (P:=fun u i j => Single i j u (tailArm e u) (tailPrice e))
  intro u hu i hi j hj
  apply single_book hu hi hj (tailArm_pos ..) _ (fun _ => suffix_bill c.start u)
  unfold tailArm
  split <;> omega

end Canvas

lemma tail_fits (hv : v ≤ u) (hw : v < amp e) :
    v ∈ early u (tailArm e u) := by
  rw [early,mem_range,Nat.lt_succ_iff]
  unfold edge tailArm
  split_ifs <;> omega

lemma early_le (h : v ∈ early u k) : v ≤ u := by
  rw [early,mem_range,Nat.lt_succ_iff,edge] at h
  split at h <;> omega

end Erdos749.Sound
