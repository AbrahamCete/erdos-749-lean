import Erdos749.ScreeCurve

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

variable {α : Type} {W : Finset α} {I : Finset ℕ} {u : ℕ → α → ℝ}

structure Window (W : Finset α) (I : Finset ℕ) (u : ℕ → α → ℝ) : Prop where
  nn : ∀ i ∈ I, ∀ x ∈ W, 0 ≤ u i x
  one : ∀ i ∈ I, ∀ x ∈ W, u i x ≤ 1
  mass : ∀ i ∈ I, ∑ x ∈ W, u i x ≤ (4:ℝ)^i

def ray (u : ℕ → α → ℝ) (i : ℕ) (x : α) := u i x / 2^i

lemma Window.pair (h : Window W I u) (hi : i ∈ I) (hj : j ∈ I) :
    ∑ x ∈ W, u i x*u j x ≤ (4:ℝ)^i := by
  refine (sum_le_sum (g:=u i) (fun x hx => ?_)).trans (h.mass i hi)
  exact mul_le_of_le_one_right (h.nn i hi x hx) (h.one j hj x hx)

lemma Window.inner (h : Window W I u) (hi : i ∈ I) (hj : j ∈ I) :
    ∑ x ∈ W, ray u i x*ray u j x ≤ curve i j := by
  unfold ray curve
  simp only [div_mul_div_comm,← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← pow_mul, mul_comm _ 2,pow_mul,show (2:ℝ)^2=4 by norm_num]
  rcases le_total i j with he|he
  · rw [min_eq_left he]; exact h.pair hi hj
  · rw [min_eq_right he]
    simpa only [mul_comm] using h.pair hj hi

def collect (I : Finset ℕ) (u : ℕ → α → ℝ) (a : ℕ → ℝ) (x : α) :=
  ∑ i ∈ I, a i * ray u i x

lemma unfold_norm (W : Finset α) (I : Finset ℕ) (u : ℕ → α → ℝ) (a : ℕ → ℝ) :
    ∑ x ∈ W, (collect I u a x)^2 =
    ∑ i ∈ I, ∑ j ∈ I, a i * a j * (∑ x ∈ W, ray u i x * ray u j x) := by
  simp only [collect,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring

lemma Window.norm (h : Window W I u) {a : ℕ → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) :
    ∑ x ∈ W, (collect I u a x)^2 ≤ 3 * ∑ i ∈ I, (a i)^2 := by
  rw [unfold_norm]
  refine le_trans ?_ (curve_cost I a)
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (h.inner hi hj) (mul_nonneg (ha i hi) (ha j hj))

def readout (W : Finset α) (u : ℕ → α → ℝ) (f : α → ℝ) (i : ℕ) :=
  ∑ x ∈ W, f x * ray u i x

/-- Bessel's inequality for arbitrary fractional tests of dyadic volumes. -/
theorem Window.bessel (h : Window W I u) {f : α → ℝ} (hf : ∀ x ∈ W, 0 ≤ f x) :
    ∑ i ∈ I, (readout W u f i)^2 ≤ 3 * ∑ x ∈ W, (f x)^2 := by
  let a := readout W u f
  have ha (i) (hi : i ∈ I) : 0 ≤ a i :=
    sum_nonneg fun x hx => mul_nonneg (hf _ hx) (div_nonneg (h.nn _ hi _ hx) (by positivity))
  have he : ∑ x ∈ W, f x * collect I u a x = ∑ i ∈ I, (a i)^2 := by
    simp only [collect,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sq];arg 2; unfold a readout
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hh := sum_mul_sq_le_sq_mul_sq W f (collect I u a)
  rw [he] at hh
  have hi := hh.trans (mul_le_mul_of_nonneg_left (h.norm ha)
    (sum_nonneg fun x _ => sq_nonneg (f x)))
  rcases (sum_nonneg (s:=I) fun i _ => sq_nonneg (a i)).eq_or_lt with hz|hz
  · change ∑ i ∈ I, (a i)^2 ≤ _
    rw [← hz];positivity
  exact le_of_mul_le_mul_right (by rw [sq,mul_left_comm,← mul_assoc] at hi;exact hi) hz

end Erdos749.Scree
