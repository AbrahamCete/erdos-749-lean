import Erdos749.LabelHarmonic

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
Logarithmic uniformity holds even if the labels and component covers
are chosen independently at each truncation. No bounded-representation
assumption is needed for this implication.
-/

open Real

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

variable {S : Set ℕ} {a M : ℕ}

def index (n : ℕ) := Nat.log 16 (n+1)

lemma lower_index (n : ℕ) : (index n : ℝ)*log 16 ≤ log (pt n) := by
  rw [← log_pow]
  apply log_le_log (by positivity)
  unfold pt
  exact_mod_cast Nat.pow_log_le_self 16 (Nat.succ_ne_zero n)

lemma upper_index (n : ℕ) : log (pt n) ≤ (index n+1:ℝ)*log 16 := by
  rw [← Nat.cast_add_one,← log_pow]
  apply log_le_log (by unfold pt; positivity)
  unfold pt
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 16) (n+1)).le

lemma spread (h : M ≤ N) :
    let t := index N + 1 - index M
    (t:ℝ)*log 16 ≤ log (pt N) - log (pt M) + 2*log 16 := by
  intro t
  have hh : index M ≤ index N := Nat.log_mono_right (Nat.add_le_add_right h _)
  have he : (t:ℝ) = index N + 1 - (index M:ℝ) := by
    unfold t
    rw [Nat.cast_sub (by omega),Nat.cast_add_one]
  rw [he]
  linarith only [lower_index N, upper_index M]

theorem windows (h : localCodes S g r d) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M N : ℕ, M ≤ N →
      harmonic (S+S) N - harmonic (S+S) M ≤ ε*(log (pt N) - log (pt M)) + B := by
  have hl : 0 < log 16 := log_pos (by norm_num)
  obtain ⟨b,hb⟩ := exists_nat_gt (1/(ε*log 16))
  have hb₀ : (0:ℝ) < b := (by positivity : 0 < 1/(ε*log 16)).trans hb
  have hb' : (1:ℝ) ≤ b*(ε*log 16) := ((div_lt_iff₀ (by positivity)).mp hb).le
  let E := (error g r (32*b+d) (32*b*(d+1)) : ℝ)
  have he' : 0 ≤ E := by unfold E; positivity
  refine ⟨(2+E)/b,by positivity,?_⟩
  intro M N hn
  let t := index N + 1 - index M
  have hh : index M ≤ index N := Nat.log_mono_right (Nat.add_le_add_right hn _)
  have h₁ : wall (index M) ≤ M := by
    have : 16^Nat.log 16 (M+1) ≤ M+1 := Nat.pow_log_le_self _ (by omega)
    unfold wall index
    omega
  have h₂ : N ≤ wall (index M + t) := by
    rw [show index M+t = index N + 1 by dsimp [t]; omega]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 16) (N+1)
    unfold wall index
    omega
  have hu : (b:ℝ)*(harmonic (S+S) N - harmonic (S+S) M) ≤ t + E := by
    apply le_trans _ (uniform_run h b (index M) t)
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (harmonic_mono _ h₂) (harmonic_mono _ h₁)) hb₀.le
  have hw : 0 ≤ log (pt N) - log (pt M) := by
    apply sub_nonneg.mpr
    apply log_le_log (by unfold pt; positivity)
    unfold pt
    gcongr
  have ht : (t:ℝ) ≤ b*(ε*(log (pt N) - log (pt M)))+2 := by
    apply le_of_mul_le_mul_right _ hl
    have hh := mul_le_mul_of_nonneg_right hb' hw
    have hs : (t:ℝ)*log 16 ≤ log (pt N) - log (pt M) + 2*log 16 := spread hn
    linarith only [hh,hs]
  apply le_of_mul_le_mul_left _ hb₀
  rw [mul_add,mul_div_cancel₀ _ hb₀.ne']
  linarith only [hu,ht]

lemma slope_zero (h : localCodes S g r d) : LogUpper (harmonic (S+S)) 0 := by
  intro ε he
  obtain ⟨B,hB,hw⟩ := windows h (ε/2) (half_pos he)
  filter_upwards [log_tendsto.eventually_gt_atTop (B/(ε/2))] with N hn
  have ht := hw 0 N (Nat.zero_le _)
  simp only [harmonic,range_zero,sum_empty,pt,Nat.cast_zero,zero_add,log_one,sub_zero] at ht
  change harmonic (S+S) N ≤ ε/2*log (pt N)+B at ht
  linarith only [ht,(div_lt_iff₀ (half_pos he)).mp hn]

theorem log_zero (h : localCodes S g r d) : upperLogDensity (S+S) = 0 := by
  apply le_antisymm ((slope_zero h).limsup (harmonic_nn _))
  apply le_limsup_of_le
  · have hh : ∀ᶠ n in atTop, harmonic (S+S) n / log (pt n) ≤ 1 := by
      filter_upwards [slope_zero h 1 (by norm_num),log_tendsto.eventually_gt_atTop 0] with n he hn
      exact (div_le_iff₀ hn).mpr he
    exact isBoundedUnder_of_eventually_le hh
  · have hn : ∀ᶠ n in atTop, 0 ≤ harmonic (S+S) n / log (pt n) :=
      Eventually.of_forall fun n => div_nonneg (harmonic_nn _ n) (log_nonneg (pt_ge n))
    intro b hb
    obtain ⟨_,h₁,h₂⟩ := (hn.and hb).exists
    exact h₁.trans h₂

theorem lower_zero (h : localCodes S g r d) : (S+S).lowerDensity = 0 :=
  le_antisymm ((slope_zero h).density le_rfl) (lower_nn _)

end Erdos749.Label
