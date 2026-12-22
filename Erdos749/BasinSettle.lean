import Erdos749.BasinClock

/-! Locating a target for representations uses a different cut
from locating it for coverage. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

variable (h : Route S Z c)


include h

lemma Route.ordered : StrictMono S :=
  strictMono_nat_of_lt_succ fun i => by rw [h.next i]; exact moves (h.live _)

lemma Route.rising : Monotone Z :=
  monotone_nat_of_le_succ fun i => (h.stages i).keeps

lemma Route.low (i n : ℕ) (hx : x < first (S i)) (hn : x ∈ Z n) : x ∈ Z i := by
  induction n with
  | zero => exact h.rising (Nat.zero_le i) hn
  | succ n ih =>
    rcases le_or_gt (n+1) i with hi|hi
    · exact h.rising hi hn
    · apply ih
      by_contra he
      have h' := (h.stages n).delay x hn he
      have := h.ordered.monotone (show i ≤ n by omega)
      exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide)
        (show S i-9 ≤ S n-9 by omega)).trans h')) hx

lemma Route.rep (i : ℕ) (ht : t < first (S i)) : sumRep (stream Z) t ≤ sumRep (↑(Z i)) t :=
  prefix_le fun _ hx ⟨_,hn⟩ => h.low _ _ (hx.trans_lt ht) hn

lemma Route.segment (hn : S 0 ≤ n) : ∃ i, S i ≤ n ∧ n < S (i+1) := by
  have he : ∃ i, n < S (i+1) := ⟨n,h.ordered.id_le (n+1)⟩
  let i := Nat.find he
  refine ⟨i,?_,Nat.find_spec he⟩
  rcases hi : i with _|j
  · exact hn
  · exact not_lt.mp (Nat.find_min he (show j < i by omega))

lemma Route.sectionAt (ht : first (S 0) ≤ t) :
    ∃ i, first (S i) ≤ t ∧ t < first (S (i+1)) := by
  have hp := (Nat.two_pow_pos _).trans_le ht
  have hh := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) ht
  obtain ⟨i,hl,hu⟩ := h.segment (show S 0 ≤ Nat.log 2 t+9 by omega)
  exact ⟨i,(Nat.pow_le_pow_right (by decide) (show S i-9 ≤ Nat.log 2 t by omega)).trans
    (Nat.pow_log_le_self _ hp.ne'),(Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) _).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma Route.coverAt (i : ℕ) : lit (stream Z) (S i) (epoch (S i)) := by
  intro u hu
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) ((h.stages i).bright u hu)
  intro x hx
  obtain ⟨hl,hh,hn⟩ := missed.mp hx
  refine missed.mpr ⟨hl,hh,fun h' => hn ?_⟩
  obtain ⟨y,hy,z,hz,he⟩ := Set.mem_add.mp h'
  exact Set.mem_add.mpr ⟨_,⟨_,hy⟩,_,⟨_,hz⟩,he⟩

lemma Route.ratio (i : ℕ) : amp (epoch (S (i+1))) ≤ 2*amp (epoch (S i)) := by
  rw [h.next,amp,amp,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (advances_one (h.live _))

end Erdos749.Basin
