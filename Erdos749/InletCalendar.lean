import Erdos749.InletStage

/-! A clock which runs forever, with a positive fraction of the bit
length in each run and a much shorter exceptional transition. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

def threshold (e : ℕ) := 2^30 * scale e
def epoch (s : ℕ) := (Nat.log 2 s - 30)/1002
def rest (e : ℕ) := 128*amp e
def nextAt (s : ℕ) := s + span (epoch s) + rest (epoch s)

lemma threshold_pos (e : ℕ) : 0 < threshold e := by
  unfold threshold scale
  positivity

lemma threshold_le (h : threshold e ≤ s) : e ≤ epoch s := by
  have hh := Nat.log_mono_right (b:=2) h
  rw [threshold,scale,← pow_add,Nat.log_pow (by decide : 1 < (2:ℕ))] at hh
  unfold epoch
  omega

lemma epoch_mono (h : s ≤ t) : epoch s ≤ epoch t := by
  have := Nat.log_mono_right (b:=2) h
  unfold epoch
  omega

lemma epoch_window (h : 2048 ≤ e) (hs : threshold e ≤ s) : Window (epoch s) s := by
  have hp := (threshold_pos _).trans_le hs
  refine ⟨h.trans (threshold_le hs),?_,?_⟩
  · rw [scale,← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 30+1002*epoch s ≤ Nat.log 2 s by
      have := threshold_le hs
      unfold epoch at *
      omega)).trans (Nat.pow_log_le_self _ hp.ne')
  · rw [scale,← pow_add]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) s).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold epoch; omega))

lemma advance (s : ℕ) : s < nextAt s := by
  have : 0 < amp (epoch s) := Nat.two_pow_pos _
  unfold nextAt rest
  omega

lemma short (h : Window (epoch s) s) : nextAt s ≤ 2*s := by
  obtain ⟨_,_⟩ := h.comfort
  have := h.spacing
  unfold nextAt span rest
  omega

lemma increment (h : Window (epoch s) s) : epoch (nextAt s) ≤ epoch s + 1 := by
  have h₁ := short h
  have h₂ := h.hi
  have h₃ : nextAt s ≤ 2^1033 * scale (epoch s) :=
    h₁.trans ((Nat.mul_le_mul_left 2 h₂.le).trans (by rw [← mul_assoc,← pow_succ']))
  have hh := Nat.log_mono_right (b:=2) h₃
  rw [scale,← pow_add,Nat.log_pow (by decide : 1 < (2:ℕ))] at hh
  unfold epoch at *
  omega

lemma clears (h : Window (epoch s) s) :
    endAt s (epoch s) ≤ before (nextAt s) (epoch (nextAt s)) := by
  have h₂ : amp (epoch (nextAt s)) ≤ 2*amp (epoch s) := by
    unfold amp
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (increment h)
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show
    s+span (epoch s) ≤ nextAt s - 32*amp (epoch (nextAt s)) by
    have hh : nextAt s = s+span (epoch s)+128*amp (epoch s) := rfl
    omega)

end Erdos749.Inlet
