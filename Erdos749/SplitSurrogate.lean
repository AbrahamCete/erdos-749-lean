import Erdos749.SplitRates

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-! The shear API is indexed by the digits of a fractional logarithm.
Every finite raw word has such an index; primality is needed only for
the two source words, never for this surrogate index. -/

open Shear

lemma log_window {R m : ℕ} (hm : m < R) :
    ∃ p : ℕ, (R:ℝ) * frac p ∈ Set.Ico (m:ℝ) (m+1) := by
  let t := (R:ℝ)+(m:ℝ)/R
  let p := ⌈exp t⌉₊
  have hr : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have ht : (R:ℝ) ≤ t := le_add_of_nonneg_right (by positivity)
  have hn : exp t ≤ p := Nat.le_ceil _
  have hp := (exp_pos _).trans_le hn
  have hl : t ≤ log p := by simpa using log_le_log (exp_pos _) hn
  have hu : log p < t+1/R := by
    rw [log_lt_iff_lt_exp hp,exp_add]
    refine (Nat.ceil_lt_add_one (exp_pos t).le).trans_le ?_
    have he : (R:ℝ) ≤ exp t := by linarith [add_one_le_exp t]
    have hx : 1 ≤ exp t *(1/R) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ hr]
      simpa using he
    linarith only [hx,mul_le_mul_of_nonneg_left (add_one_le_exp (1/R)) (exp_pos t).le]
  have htag : tag p = R := by
    rw [tag,Nat.floor_eq_iff (log_natCast_nonneg p)]
    refine ⟨ht.trans hl,hu.trans_le ?_⟩
    unfold t
    rw [add_assoc,← add_div,add_le_add_iff_left,div_le_one hr]
    exact_mod_cast hm
  refine ⟨p,?_⟩
  rw [Set.mem_Ico,frac,htag]
  unfold t at hl hu
  field_simp at hl hu
  constructor <;> linarith

lemma early_surj {k m : ℕ} (hm : m < res k) : ∃ p, early k p = m := by
  obtain ⟨p,hp⟩ := log_window hm
  exact ⟨p,(Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) (frac_pos p))).mpr hp⟩

def numeric (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => f i + radix i*numeric f i

lemma numeric_lt (f : ℕ → ℕ) (hf : ∀ i, f i < radix i) (k) : numeric f k < res k := by
  induction k with
  | zero => exact res_pos _
  | succ k ih =>
    rw [numeric,res_step]
    have := Nat.mul_le_mul_left (radix k) ih
    rw [Nat.mul_succ] at this
    have := hf k
    omega

lemma word_exists (f : ℕ → ℕ) (hf : ∀ i, f i < radix i) (k) :
    ∃ p, ∀ i < k, x i p = f i := by
  obtain ⟨p,hp⟩ := early_surj (numeric_lt f hf k)
  refine ⟨p,?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have he : x k p = f k := by
      rw [x,hp,numeric,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf k)]
    rw [early_step,numeric,he] at hp
    have hs := Nat.eq_of_mul_eq_mul_left (radix_pos k) (Nat.add_left_cancel hp)
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact ih hs i h
    · exact he

def index (k : ℕ) (f : ℕ → ℕ) := if hf : ∀ i, f i < radix i then
  (word_exists f hf k).choose else 0

lemma index_spec {i k : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f i < radix i) (hi : i < k) :
    x i (index k f) = f i := by
  rw [index,dite_eq_left hf]
  exact (word_exists f hf k).choose_spec i hi

end Erdos749.Split
