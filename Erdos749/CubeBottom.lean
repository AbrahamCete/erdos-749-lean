import Erdos749.CubeBudget

/-! The uncovered fibre is paid for by small, nonempty fibres. -/

open Finset
noncomputable section
namespace Erdos749.Moment

def low (d n : ℕ) := (slots n).powerset.filter fun U => 0 < U.card ∧ U.card ≤ d+1

def safe (g n : ℕ) (f : Finset ℕ → ℝ) (F : Finset ℕ) :=
  if 0 < count n F ∧ count n F ≤ g then |f F| else 0

def miss (n : ℕ) (f : Finset ℕ → ℝ) (F : Finset ℕ) :=
  if hits n F = ∅ then |f F| else 0

def high (g n : ℕ) (f : Finset ℕ → ℝ) (F : Finset ℕ) :=
  if g < count n F then |f F| else 0

lemma safe_pos (g n f F) : 0 ≤ safe g n f F := by unfold safe; split <;> positivity

lemma low_sub {n d : ℕ} {U : Finset ℕ} (h : U ∈ low d n) : U ⊆ slots n :=
  mem_powerset.mp (mem_filter.mp h).1

lemma Coin.mono_on (b : Coin) (S : Finset ℕ) {f g : Finset ℕ → ℝ}
    (h : ∀ F ⊆ S, f F ≤ g F) : b.E S f ≤ b.E S g :=
  sum_le_sum fun F hF => mul_le_mul_of_nonneg_left (h F (mem_powerset.mp hF)) (b.wt_pos _ _)

lemma Coin.indicator (b : Coin) {S T : Finset ℕ} (ht : T ⊆ S) (c : ℝ) :
    b.E S (fun F => if T ⊆ F then c else 0) = (∏ i ∈ T, b.p i) * c := by
  rw [b.on_factor ht _ (by simp),b.const]

lemma lower_range {d n : ℕ} {f : Finset ℕ → ℝ}
    (h : ∀ W ⊆ slots n, d < W.card → alt f W = 0)
    (B : Finset ℕ) (hb : B ⊆ slots n) :
    |f ∅| ≤ |f ∅| * 2^d * (1/2:ℝ)^B.card +
      ∑ U ∈ low d n, if U ⊆ B then |f U| else 0 := by
  by_cases hh : d < B.card
  · apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans (lower_interpolate hh fun W hw => h W (hw.trans hb))
    rw [← sum_filter, ← sum_filter]
    refine le_of_eq (sum_congr ?_ fun _ _ => rfl)
    ext U
    simp only [low,mem_filter,mem_powerset]
    have ht (hu : U ⊆ B) := hu.trans hb
    tauto
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun U _ => by split <;> positivity)
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)

lemma low_cost (b : Coin) {d n : ℕ} {f : Finset ℕ → ℝ}
    (h : ∀ W ⊆ slots n, d < W.card → alt f W = 0) (hm : 4*((d:ℝ)+2) ≤ b.total n) :
    3 * |f ∅| ≤ 2 * ∑ U ∈ low d n, b.cost n U * |f U| := by
  have he := (b.half n).mono_on (slots n) (lower_range h)
  rw [Coin.const, Coin.add, Coin.scale, Coin.sum _ _ _ (fun U F => if U ⊆ F then |f U| else 0)] at he
  have hu : ∑ U ∈ low d n, (b.half n).E (slots n) (fun F => if U ⊆ F then |f U| else 0) ≤
      (1/2:ℝ) * ∑ U ∈ low d n, b.cost n U * |f U| := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun U hU => ?_
    have hp : (2:ℝ) ≤ 2^U.card :=
      le_self_pow₀ (by norm_num) (mem_filter.mp hU).2.1.ne'
    rw [Coin.indicator _ (low_sub hU),Coin.half_cost, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp (b.cost_pos n U)]
  linarith only [he,hu,mul_le_mul_of_nonneg_left (b.half_budget hm) (abs_nonneg (f ∅))]

def credit (g n : ℕ) (f : Finset ℕ → ℝ) (U F : Finset ℕ) :=
  if hits n F = U then safe g n f F else 0

lemma credit_sum (d g n : ℕ) (f : Finset ℕ → ℝ) (F : Finset ℕ) :
    ∑ U ∈ low d n, credit g n f U F ≤ safe g n f F := by
  unfold credit
  by_cases h : hits n F ∈ low d n
  · simp [h]
  · simp [h,safe_pos]

lemma bottom_point (b : Coin) {d n g : ℕ} {f : Finset ℕ → ℝ}
    (h : Cube n d f) (hg : d+1 ≤ g) (hm : 4*((d:ℝ)+2) ≤ b.total n) (F : Finset ℕ) :
    3 * miss n f F ≤ 2 * ∑ U ∈ low d n, b.cost n U * credit g n f U (F ∪ ends n U) := by
  by_cases he : hits n F = ∅
  · have hh := low_cost b (f := fun U => f (F ∪ ends n U)) (h F) hm
    simp only [show F ∪ ends n ∅ = F by simp [ends]] at hh
    rw [miss,ite_eq_left he]
    apply le_trans hh
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun U hU => ?_
    obtain ⟨hl,hu⟩ := (mem_filter.mp hU).2
    simp [credit,safe,count,hits_add F (low_sub hU),he,hl,hu.trans hg]
  · rw [miss,ite_eq_right he,mul_zero]
    apply mul_nonneg (by norm_num)
    refine sum_nonneg fun U _ => mul_nonneg (b.cost_pos _ _) ?_
    unfold credit; split; exact safe_pos _ _ _ _; exact le_rfl

theorem bottom (b : Coin) {d n g N : ℕ} {f : Finset ℕ → ℝ}
    (h : Cube n d f) (hg : d+1 ≤ g) (hm : 4*((d:ℝ)+2) ≤ b.total n) (hn : n < N) :
    3 * b.E (range N) (miss n f) ≤ 2 * b.E (range N) (safe g n f) := by
  have he := b.mono (range N) (bottom_point b h hg hm)
  rw [Coin.scale, Coin.scale, Coin.sum _ _ _ (fun U F => b.cost n U * credit g n f U (F ∪ ends n U))]
    at he
  apply le_trans he
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (b.mono _ (credit_sum d g n f))
  rw [Coin.sum _ _ _ (credit g n f)]
  refine sum_le_sum fun U hu => ?_
  have hU := low_sub hu
  rw [Coin.scale, Coin.cost, show (∏ i ∈ U, b.prob n i) = ∏ i ∈ ends n U, b.p i from
    (ends_prod hU b.p).symm, ← Coin.force b (ends_range hn hU) (credit g n f U)]
  apply b.mono
  intro F
  split
  · exact le_rfl
  · unfold credit; split; exact safe_pos _ _ _ _; exact le_rfl

end Erdos749.Moment
