import Erdos749.ScreeCoupon

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}


variable {A : Set ℕ} {α β δ η : ℝ}
variable {I : Finset ℕ}

def middle (n u : ℕ) := (range (n+1)).filter fun i => u ≤ i ∧ i+u ≤ n

lemma inside (hi : i ∈ middle n u) : u ≤ i ∧ i+u ≤ n := (mem_filter.mp hi).2

def error (α : ℝ) := 4*α + 8 + 6/α

theorem curb (ha : 0 < α) (h : F ⊆ G) (hc : height F ≤ C)
    (hs : α*2^n ≤ F.card) (hu : u ≤ n) :
    α^2 * meter G n (middle n u) ≤ 6*((C-2:ℕ):ℝ) + error α / 2^u := by
  have hh : α*2^u ≤ (F.card:ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hu) ha.le).trans hs
  have hf : F.Nonempty := card_pos.mp (by exact_mod_cast
    (show (0:ℝ) < F.card from (by positivity : 0 < α*2^u).trans_le hh))
  have hl := price_low (I:=middle n u) (fun i hi => (inside hi).1)
  have he := price_high ha hs (I:=middle n u) (u:=u) (fun i hi => (inside hi).2)
  have hp := sum_le_sum (s:=middle n u) (fun i _ => rebate_point ha h hs i)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hp
  have hv : ∑ i ∈ middle n u, fee F i ≤ 2/2^u + 4/(α*2^u) := by
    unfold fee
    rw [sum_add_distrib];exact add_le_add hl he
  refine hp.trans ((add_le_add (reserve hf hc (middle n u))
    (mul_le_mul_of_nonneg_left hv (by positivity))).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (div_le_div_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 1) (by positivity) hh)) (by norm_num)) (le_refl _)).trans_eq ?_
  unfold error
  field_simp
  ring

theorem regular (hc : ∀ᶠ t in atTop, sumRep A t ≤ C)
    (ha : 0 < α) (hα : α^2 < 2*(A+A).lowerDensity) :
    ∀ᶠ n in atTop, ∀ u ≤ n, α^2 * meter (Erdos749.box A (4^n)) n (middle n u) ≤
      6*((C-2:ℕ):ℝ) + error α / 2^u := by
  obtain ⟨a,hs⟩ := bounded hc
  filter_upwards [tail_size hα a] with n hn
  exact fun u hu => curb ha (tail_sub ..) (hs _) hn hu

def Persistent (A : Set ℕ) (B : ℝ) :=
  ∀ u, ∃ᶠ n in atTop, B ≤ meter (Erdos749.box A (4^n)) n (middle n u)

lemma penalty {B : ℝ} (hc : ∀ᶠ t in atTop, sumRep A t ≤ C) (ht : Persistent A B)
    (ha : 0 < α) (hα : α^2 < 2*(A+A).lowerDensity) :
    α^2 * B ≤ 6*((C-2:ℕ):ℝ) := by
  by_contra! h
  have hg := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨u,hu⟩ := (hg.eventually (eventually_gt_atTop (error α/(α^2 * B-6*((C-2:ℕ):ℝ))))).exists
  obtain ⟨n,hn,hr,hg⟩ := ((ht u).and_eventually
    ((regular hc ha hα).and (eventually_ge_atTop u))).exists
  have he := (mul_le_mul_of_nonneg_left hn (sq_nonneg α)).trans (hr u hg)
  rw [div_lt_iff₀ (by linarith : 0 < α^2 * B-6*((C-2:ℕ):ℝ))] at hu
  have hh : error α/2^u < α^2*B-6*((C-2:ℕ):ℝ) :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- A nonlocal upper bound. Only the interior cuts contribute, and the
scales witnessing a given total may vary with the two horizons. -/
theorem ceiling {B : ℝ} (hc : ∀ᶠ t in atTop, sumRep A t ≤ C)
    (hb : 0 < B) (ht : Persistent A B) :
    (A+A).lowerDensity ≤ 3*((C-2:ℕ):ℝ)/B := by
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := exists_between h
  have hp : (0:ℝ) < q := lt_of_le_of_lt (by positivity) hq
  have hr := penalty hc ht (show 0 < √(2*q) by positivity)
    (by rw [Real.sq_sqrt (by positivity)];linarith)
  rw [Real.sq_sqrt (by positivity)] at hr
  rw [div_lt_iff₀ hb] at hq
  linarith

end Erdos749.Scree
