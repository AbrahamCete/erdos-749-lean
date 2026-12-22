import Erdos749.SoundFolds

/-! Uniform coverage targets for any two labels, even the same label. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}

variable {x y t : ℕ} {S : WordSet I} {L : Finset I}

def holes (S : WordSet I) (v m : ℕ) (i j : I) :=
  (range m).filter fun t => ¬Hit S v m i j t

def Covered (S : WordSet I) (v m : ℕ) (i j : I) (a : ℕ) :=
  #(holes S v m i j) * a ≤ m

lemma trial_mass (ha : a ≤ 2^(v/2)) (hm : 2^v ≤ 2*m) (L : Finset I) (h t : ℕ)
    (i j : I) :
    (a:ℝ)^2 ≤ 4 * (toss L a h).mass (trials m t) (pair v m t i j) := by
  have he : freq a v = pitch a v :=
    min_eq_right ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
  have hs : (2^(v/2:ℕ) : ℝ)^2 ≤ 4 * #(trials m t) := by
    have hu : (2^(v/2:ℕ) : ℕ)^2 ≤ 2^v := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast (show (2^(v/2:ℕ) : ℕ)^2 ≤ 4 * #(trials m t) by
      have := many m t; omega)
  calc
    _ = ((2:ℝ)^(v/2))^2 * (freq a v)^2 := by rw [he,pitch]; field_simp
    _ ≤ (4 * #(trials m t)) * (freq a v)^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = 4 * ∑ _ ∈ trials m t, (freq a v)^2 := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => pair_pay ..) (by norm_num)

lemma no_holes (hm : 0 < m) (hi : slice S v m i = range m) (hj : slice S v m j = range m)
    (a : ℕ) : Covered S v m i j a := by
  have h : ∀ t ∈ range m, Hit S v m i j t := fun t ht =>
    ⟨0,by rw [hi]; exact mem_range.mpr hm,t,by rwa [hj],by rw [zero_add]⟩
  have he : holes S v m i j = ∅ :=
    filter_false_of_mem fun t ht => not_not.mpr (h t ht)
  simp [Covered,he]

lemma failed (hv : v ≤ h) (hm : m ≤ 2^v) (hm' : 2^v ≤ 2*m)
    (hi : i ∈ L) (hj : j ∈ L) (ha : a ≤ 2^(v/2)) (t : ℕ) :
    Safe (toss L a h) (fun S => Hit S v m i j t) (exp (-((a:ℝ)^2/4))) := by
  apply Safe.by_cost (f:=missed (trials m t) (pair v m t i j))
  · refine ((toss L a h).miss _ _ (trials_pair ..) (trials_inside hv hm hi hj a t)).trans ?_
    rw [exp_le_exp]
    linarith [trial_mass ha hm' L h t i j]
  · exact fun _ _ => missed_nn ..
  · intro S _ hs
    unfold missed at hs
    split at hs
    · next he =>
      obtain ⟨x,hx,hs⟩ := he
      exact trial_hit hx hs
    · exact (lt_irrefl _ hs).elim

lemma failed_total (hv : v ≤ h) (hm : m ≤ 2^v) (hm' : 2^v ≤ 2*m)
    (hi : i ∈ L) (hj : j ∈ L) (ha : a ≤ 2^(v/2)) :
    (toss L a h).avg (fun S => (#(holes S v m i j) : ℝ)) ≤
      m * exp (-((a:ℝ)^2/4)) := by
  let f (t : ℕ) := loss (fun S : WordSet I => Hit S v m i j t)
  have he : (fun S : WordSet I => (#(holes S v m i j) : ℝ)) = pay (range m) f := by
    funext S
    unfold holes pay
    rw [← sum_boole]
    exact sum_congr rfl fun t _ => by simp [f,loss]
  rw [he]
  simpa only [card_range] using (toss L a h).pay_avg (F:=range m) (w:=f)
    (A:=exp (-((a:ℝ)^2/4))) (fun t _ => failed hv hm hm' hi hj ha t)

lemma coverage (hv : v ≤ h) (hm : m ≤ 2^v) (hm' : 2^v ≤ 2*m)
    (hi : i ∈ L) (hj : j ∈ L) (ha : 4*(a+n) ≤ a^2) :
    Safe (toss L a h) (fun S => Covered S v m i j a) (exp (-n)) := by
  have hp := Nat.two_pow_pos v
  have hm₀ : 0 < m := by omega
  by_cases hh : 2^(v/2) ≤ a
  · have hs := (full_tape hv hm hi hh).both (full_tape hv hm hj hh)
    exact (hs.weaken fun _ _ he => no_holes hm₀ he.1 he.2 a).mono (by rw [add_zero]; positivity)
  have hr : 4*((a:ℝ)+n) ≤ (a:ℝ)^2 := by exact_mod_cast ha
  have hc : (a:ℝ)*exp (-((a:ℝ)^2/4)) ≤ exp (-n) := by
    have h₁ : (a:ℝ) ≤ exp a := by linarith [add_one_le_exp (a:ℝ)]
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith
  apply Safe.by_cost (f:=fun S => ((a:ℝ)/m) * #(holes S v m i j))
  · rw [Draw.scale]
    refine (mul_le_mul_of_nonneg_left (failed_total hv hm hm' hi hj (le_of_not_ge hh))
      (by positivity : 0 ≤ (a:ℝ)/m)).trans ?_
    rwa [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  · exact fun _ _ => by positivity
  · intro S _ hs
    rw [div_mul_eq_mul_div,div_lt_one (by positivity),mul_comm] at hs
    exact le_of_lt (by exact_mod_cast hs : #(holes S v m i j) * a < m)

end Erdos749.Sound
