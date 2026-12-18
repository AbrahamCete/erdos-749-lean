import Erdos749.TrapBands

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {bad : ℕ → Prop} {W : ℕ → ℕ}

def weight (bad : ℕ → Prop) (W : ℕ → ℕ) (j : ℕ) := if bad j then W j else 1

structure Budget (bad : ℕ → Prop) (W : ℕ → ℕ) : Prop where
  mono : Monotone W
  pay : ∀ s, 1 + ∑ j ∈ range s, weight bad W j ≤ W s

lemma Budget.pos (h : Budget bad W) (s : ℕ) : 0 < W s :=
  (Nat.succ_le_iff.mp ((Nat.le_add_right _ _).trans (h.pay _)))

lemma free.shorter (h : free R M bad s) (hj : j ≤ s) : free R M bad j :=
  fun i hi => h i (hi.trans_le hj)

lemma avoids.mono (h : avoids R k F) (ht : T ⊆ F) : avoids R k T :=
  fun _ hu => h _ (hu.trans ht)

/-- Uniform local count. M is a tolerated small-scale exception;
the same forbidden pattern rule is required on the whole interval. -/
theorem local_bound (hb : Budget bad W) (hm : 0 < M) (hu : free R M bad s)
    (h : avoids R (k+1) F) (hf : F ⊆ Ico a (a+2^s*M)) :
    F.card ≤ M*W s^k := by
  induction s using Nat.strong_induction_on generalizing a k F with
  | h s ih =>
    cases k with
    | zero =>
      rw [pow_zero,mul_one]
      exact h.one.trans hm
    | succ k =>
      by_cases hp : F.Nonempty
      · let x := F.min' hp
        have hx := min'_mem F hp
        have hj : F ⊆ Ico x (x+2^s*M) := by
          intro y hy
          have ha : a ≤ x := (mem_Ico.mp (hf hx)).1
          have := (mem_Ico.mp (hf hy)).2
          exact mem_Ico.mpr ⟨min'_le _ _ hy,by omega⟩
        have hh (j : ℕ) (hjs : j ∈ range s) :
            (band F x M j).card ≤ M*W s^k * weight bad W j := by
          have hlt := mem_range.mp hjs
          have hw := Nat.mul_le_mul_left M (Nat.pow_le_pow_left (hb.mono hlt.le) k)
          rw [weight]
          split
          next =>
            have hs := ih j hlt (hu.shorter hlt.le)
              (h.mono (inter_subset_left (s₂ := Ico (x+2^j*M) (x+2^(j+1)*M))))
              (band_in F x M j)
            rw [pow_succ (W j),← mul_assoc] at hs
            exact hs.trans (Nat.mul_le_mul_right _ hw)
          next h' =>
            rw [mul_one]
            exact (ih j hlt (hu.shorter hlt.le)
              (h.reduce hx hm (hu j hlt h')) (band_in F x M j)).trans hw
        calc
          _ ≤ M + ∑ j ∈ range s, (band F x M j).card := band_count hj
          _ ≤ M*W s^k + ∑ j ∈ range s, M*W s^k * weight bad W j := by
            exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (pow_pos (hb.pos s) k)) (sum_le_sum hh)
          _ = M*W s^k * (1+∑ j ∈ range s, weight bad W j) := by
            rw [← Finset.mul_sum,mul_add,mul_one]
          _ ≤ M*W s^(k+1) := by
            rw [pow_succ,← mul_assoc]
            exact Nat.mul_le_mul_left _ (hb.pay s)
      · simp [not_nonempty_iff_eq_empty.mp hp]

lemma regular_budget : Budget (fun _ => False) (fun j => j+1) := by
  exact ⟨fun _ _ h => Nat.succ_le_succ h,fun _ => by simp [weight,add_comm]⟩

end Erdos749.Trap
