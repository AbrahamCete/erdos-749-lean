import Erdos749.BasaltOutlier

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

lemma pay {x y : ℝ} (h : x ≤ y+2*k) :
    x ≤ y + 2*∑ i ∈ range k, if y+2*i < x then (1:ℝ) else 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [sum_range_succ]
    push_cast at h
    split
    · have hs : ∑ i ∈ range k, (if y+2*i < x then (1:ℝ) else 0) = k := by
        have h' (i : ℕ) (hi : i ∈ range k) : y+2*i < x := by
          have : (i:ℝ) < k := by exact_mod_cast mem_range.mp hi
          linarith
        exact (sum_congr rfl (fun i hi => ite_eq_left (h' i hi))).trans (by simp)
      rw [hs];linarith
    · rw [add_zero];apply ih;linarith

variable (W : Survey F w)

theorem entropy (hc : height F ≤ C) (m : ℕ) :
    ∑ x ∈ F, expense W m x ≤ F.card * ((w:ℝ)*Nat.log 2 C+28) := by
  rcases F.eq_empty_or_nonempty with h|h
  · subst F;simp
  obtain ⟨y,_,hy⟩ := exists_max_image F (expense W m) h
  obtain ⟨k,hk⟩ := exists_nat_gt (expense W m y)
  have he (x : ℕ) (hx : x ∈ F) : expense W m x ≤ limit w C + 2*k := by
    have hl : 0 ≤ limit w C := by unfold limit;positivity
    exact (hy x hx).trans (by linarith)
  have hb (t : ℕ) : ((costly W m C t).card:ℝ) ≤ F.card * ((1:ℝ)/2^t) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast outlier W hc m t
  refine (sum_le_sum (fun x hx => pay (he x hx))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum,sum_comm]
  have hs : ∑ t ∈ range k, ((costly W m C t).card:ℝ) ≤ F.card*2 :=
    (sum_le_sum (fun t _ => hb t)).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric k) (by positivity))
  simp only [sum_boole]
  unfold costly at hs
  unfold limit at *
  linarith

end Erdos749.Basalt
