import Erdos749.MarkedErase
import Erdos749.MarkedMobius

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! A five-hit model with mean tending to 9/4. The coefficients of
orders zero to three are fixed by the desired moments. Only the fourth
coefficient is adjusted, to set the empty-set mass exactly to zero. -/

def mu : ℝ := 9/4
def base : Seq := fun j => if j ≤ 3 then 1 else if j = 4 then 7456/10935
                           else if j = 5 then 4544/19683 else 0
def rates (n) := (profile mu).prob n
def adjust (n : ℕ) (j : ℕ) : ℝ :=
  if j = 4 then base 4 - coeff (rates n) base (slots n) 0 / elem (rates n) (slots n) 4
  else base j

def target (k : ℕ) :=
  ∑ j ∈ range 6, (-1:ℝ)^j * base (j+k) * limitE mu j

lemma mu_pos : 0 ≤ mu := by norm_num [mu]

lemma base_zero : target 0 = 0 := by
  norm_num [target,limitE,base,mu,Finset.sum_range_succ,Nat.factorial]

lemma base_pos {k : ℕ} (hk : k ∈ Icc 1 5) : 0 < target k := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  interval_cases k <;> norm_num [target,limitE,base,mu,Finset.sum_range_succ,Nat.factorial]

lemma adjusts : ∀ j, Tendsto (fun n => adjust n j) atTop (𝓝 (base j)) := by
  have he : Tendsto (fun n => coeff (rates n) base (slots n) 0) atTop (𝓝 0) := by
    rw [← base_zero]
    exact tendsto_finsetSum _ fun j _ => (full_limit mu_pos j).const_mul _
  have hx := he.div (full_limit mu_pos 4) (by norm_num [limitE,mu,Nat.factorial])
  rw [zero_div] at hx
  intro j
  by_cases hj : j = 4
  · subst j
    simpa only [adjust,ite_true,sub_zero,Pi.div_apply,rates] using hx.const_sub (base 4)
  simp only [adjust,ite_eq_right hj]
  exact tendsto_const_nhds

lemma coeff_limit {D : ℕ → Finset ℕ} (hs : ∀ n, D n ⊆ slots n)
    (hc : ∀ n, (D n).card ≤ 5) (k) :
    Tendsto (fun n => coeff (rates n) (adjust n) (slots n \ D n) k) atTop (𝓝 (target k)) :=
  tendsto_finsetSum _ fun j _ =>
    ((adjusts (j+k)).const_mul _).mul (erased_limit mu_pos hs hc j)

lemma positive_late :
    ∀ᶠ n in atTop, ∀ k ∈ Icc 1 5, ∀ S ⊆ slots n, S.card ≤ 5 →
      0 < coeff (rates n) (adjust n) (slots n \ S) k := by
  rw [Finset.eventually_all]
  intro k hk
  let f := fun n S => coeff (rates n) (adjust n) (slots n \ S) k
  have hex (n : ℕ) : ∃ S ⊆ slots n, S.card ≤ 5 ∧
      (0 < f n S → ∀ T ⊆ slots n, T.card ≤ 5 → 0 < f n T) := by
    by_cases h : ∀ T ⊆ slots n, T.card ≤ 5 → 0 < f n T
    · exact ⟨∅,empty_subset _,by simp,fun _ => h⟩
    push Not at h
    obtain ⟨T,ht,hc,hf⟩ := h
    exact ⟨T,ht,hc,fun he => (not_lt_of_ge hf he).elim⟩
  choose D hD hc hh using hex
  filter_upwards [(coeff_limit hD hc k).eventually (lt_mem_nhds (base_pos hk))]
    with n hn using hh n hn

lemma adjust_top (n j) (hj : 5 < j) : adjust n j = 0 := by
  simp [adjust,base,show ¬j ≤ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega]

lemma coeff_zero (n) (h : elem (rates n) (slots n) 4 ≠ 0) :
    coeff (rates n) (adjust n) (slots n) 0 = 0 := by
  have he :
      coeff (rates n) (adjust n) (slots n) 0 - coeff (rates n) base (slots n) 0 =
        -(coeff (rates n) base (slots n) 0) := by
    conv_lhs => rw [coeff,coeff,← sum_sub_distrib]
    rw [sum_eq_single 4]
    · simp only [Nat.add_zero,adjust,ite_true]
      field_simp
      ring
    · intro j _ hj
      simp only [Nat.add_zero,adjust,ite_eq_right hj,sub_self]
    · simp
  linarith only [he]

end Erdos749.Moment.Marked
