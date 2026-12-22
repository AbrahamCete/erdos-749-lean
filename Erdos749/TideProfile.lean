import Erdos749.TidePressure

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
/-! A square-root asymptotic is sufficient, but not necessary:
a uniform lower bound on fixed relative intervals also works. -/

def Regular (A : Set ℕ) (c : ℝ) :=
  Tendsto (fun n : ℕ => preCount A n / √(n : ℝ)) atTop (𝓝 c)

def row (A : Set ℕ) (i j : ℕ) := box A (i+j) \ box A i

def Macro (A : Set ℕ) (c : ℝ) :=
  ∀ T : ℕ, 0 < T → ∃ K : ℕ, ∀ i j : ℕ, K ≤ i → i+j ≤ T*j →
    c*j ≤ (row A i j).card * √((i+j : ℕ) : ℝ)

lemma row_card (A : Set ℕ) (i j : ℕ) :
    ((row A i j).card : ℝ) = preCount A (i+j) - preCount A i := by
  have hh : box A i ⊆ box A (i+j) := fun _ h =>
    mem_box.mpr ⟨(mem_box.mp h).1.trans_le (by omega),(mem_box.mp h).2⟩
  rw [row,card_sdiff_of_subset hh,Nat.cast_sub (card_le_card hh)]
  rfl

lemma mem_row {x : ℕ} : x ∈ row A i j ↔ i ≤ x ∧ x < i+j ∧ x ∈ A := by
  constructor
  · intro hx
    obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hu,ha⟩ := mem_box.mp hl
    exact ⟨le_of_not_gt fun h => hh (mem_box.mpr ⟨h,ha⟩),hu,ha⟩
  · rintro ⟨hl,hu,ha⟩
    exact Finset.mem_sdiff.mpr ⟨mem_box.mpr ⟨hu,ha⟩,fun h => hl.not_gt (mem_box.mp h).1⟩

lemma gain (hi : 0 ≤ u) (hv : u ≤ v) (hc : 0 < c) (ht : 0 ≤ (T : ℝ))
    (hT : v ≤ T*(v-u)) :
    c/4 * (v-u) ≤ ((c-c/(8*(T:ℝ)))*√v - (c+c/(8*(T:ℝ)))*√u) * √v := by
  have ha : √u ≤ √v := sqrt_le_sqrt hv
  have hb : (v-u)/2 ≤ (√v - √u) * √v := by
    nlinarith [sq_sqrt hi,sq_sqrt (hi.trans hv),sq_nonneg (√v-√u)]
  have he : (√v + √u)*√v ≤ 2*v := by
    nlinarith [mul_le_mul_of_nonneg_right ha (sqrt_nonneg v),sq_sqrt (hi.trans hv)]
  have hh : c/(8*(T:ℝ)) * (2*v) ≤ c*(v-u)/4 := by
    rcases eq_or_lt_of_le ht with hx | hx
    · rw [← hx]
      simp only [mul_zero,div_zero,zero_mul]
      exact div_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hv)) (by norm_num)
    field_simp
    nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hb hc.le,
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ c/(8*(T:ℝ)))).trans hh]

theorem Regular.macro (h : Regular A c) (hc : 0 < c) : Macro A (c/4) := by
  intro T hT
  let δ := c/(8*(T:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp h δ hd).and (eventually_gt_atTop 0))
  have bound (n : ℕ) (hn : K ≤ n) :
      (c-δ)*√(n : ℝ) ≤ preCount A n ∧ preCount A n ≤ (c+δ)*√(n : ℝ) := by
    obtain ⟨hx,hh⟩ := hK n hn
    rw [Real.dist_eq, abs_lt] at hx
    rw [← le_div_iff₀ (by positivity),← div_le_iff₀ (by positivity)]
    constructor <;> linarith
  refine ⟨K,?_⟩
  intro i j hi hj
  rw [row_card]
  have hs : (i : ℝ) ≤ ↑(i+j : ℕ) := by exact_mod_cast Nat.le_add_right i j
  have hp : (↑(i+j : ℕ) : ℝ) - i = j := by push_cast; ring
  have hz : (↑(i+j : ℕ) : ℝ) ≤ T*((↑(i+j : ℕ) : ℝ)-i) := by
    rw [hp]
    exact_mod_cast hj
  have he := gain (by positivity : (0 : ℝ) ≤ i) hs hc (by positivity) hz
  rw [hp] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub (bound (i+j) (by omega)).1 (bound i hi).2) (sqrt_nonneg _))

end Erdos749.Tide
