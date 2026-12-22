import Erdos749.CanyonGauge

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

/-- Paying a digit of width between d and h. -/
structure Window (D d h : ℕ) : Prop where
  pos : 0 < d
  wide : 6*D ≤ 2^d
  span : d ≤ h

def floorCost (q : ℝ) (d : ℕ) := 4*q/d
def baseCost (q : ℝ) (B h : ℕ) := (B+1:ℝ)*q*4^h
def bump (D : ℕ) := 3*(D:ℝ)+1

variable {q x y T δ : ℝ}

lemma squeeze (hw : Window D d h) (hu : d ≤ u)
    (hd : 0 ≤ δ) (hf : δ ≤ D/(4:ℝ)^u) (m a : ℕ) :
    (exp (angle m a u)-1)*δ ≤ 1/2 ∧
    (exp (angle m a u)-1)*δ*gauge m a ≤ (3*(D:ℝ))*gauge m (a+u) := by
  have he : 6*(D:ℝ) ≤ 2^u := by
    exact_mod_cast hw.wide.trans (Nat.pow_le_pow_right (by decide : 0<2) hu)
  have hc : 3*(D:ℝ)/2^u ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  by_cases hm : m ≤ a
  · rw [angle,ite_eq_left hm]
    have hg : (exp (1+u*log 2)-1)*δ ≤ 3*(D:ℝ)/2^u := calc
      _ ≤ (3*2^u)*(D/(4:ℝ)^u) := mul_le_mul (angle_exp u) hf hd (by positivity)
      _ = _ := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow]; field_simp
    refine ⟨hg.trans hc,(mul_le_mul_of_nonneg_right hg (gauge_pos _ _).le).trans ?_⟩
    rw [spent_late hm u];exact le_of_eq (by field_simp)
  · rw [angle,ite_eq_right hm]
    have hg : (exp 1 - 1)*δ ≤ 3*(D:ℝ)/4^u := by
      rw [mul_div_assoc]
      exact mul_le_mul (by linarith [Real.exp_one_lt_d9]) hf hd (by norm_num)
    refine ⟨hg.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) u)).trans hc),?_⟩
    calc
      _ ≤ (3*(D:ℝ)/4^u)*(4^u*gauge m (a+u)) :=
        mul_le_mul hg (spent m a u) (gauge_pos _ _).le (by positivity)
      _ = _ := by field_simp

lemma charge (hw : Window D d h) (hu : d ≤ u) (hv : u ≤ h) (hq : 0 ≤ q)
    (hT : baseCost q B h ≤ T) (m a : ℕ) :
    band B m a * q ≤ angle m a u * floorCost q d / 2 + T * gauge m (a+u) := by
  have ht : 0 ≤ T := (show 0 ≤ baseCost q B h by unfold baseCost; positivity).trans hT
  have hp := hw.pos
  have hf : 0 ≤ floorCost q d := by unfold floorCost;positivity
  have hg := gauge_pos m (a+u)
  by_cases hm : m ≤ a
  · rw [band,ite_eq_left hm,one_mul,angle,ite_eq_left hm]
    apply le_add_of_le_of_nonneg _ (by positivity)
    have he : (d:ℝ) ≤ 2*(1+u*log 2) := (Nat.cast_le.mpr hu).trans (angle_cover u)
    unfold floorCost
    field_simp
    linarith [mul_le_mul_of_nonneg_left he hq]
  · rw [band,ite_eq_right hm]
    have := angle_one m a u
    apply le_add_of_nonneg_of_le (by positivity) _
    calc
      _ = (B+1:ℝ)*q*gauge m a := by ring
      _ ≤ (B+1:ℝ)*q*(4^h*gauge m (a+u)) :=
        mul_le_mul_of_nonneg_left ((spent m a u).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hv) hg.le)) (by positivity)
      _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hT hg.le

theorem advance (hw : Window D d h) (hu : d ≤ u) (hv : u ≤ h) (hq : 0 ≤ q)
    (hT : baseCost q B h ≤ T) (hd : 0 ≤ δ) (hf : δ ≤ D/(4:ℝ)^u)
    (hx : x ≤ floorCost q d + T * gauge m a)
    (hy : angle m a u * y ≤ (exp (angle m a u)-1)*(x*δ) + band B m a*q) :
    y ≤ floorCost q d + bump D*T * gauge m (a+u) := by
  let c := (exp (angle m a u)-1)*δ
  have ha := angle_one m a u
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))) hd
  have hg := gauge_pos m (a+u)
  have ht : 0 ≤ T := (show 0 ≤ baseCost q B h by unfold baseCost; positivity).trans hT
  have hm : 0 ≤ floorCost q d := by unfold floorCost;positivity
  obtain ⟨hl,hr⟩ := squeeze hw hu hd hf m a
  have he : c*x ≤ floorCost q d / 2 + 3*D*T*gauge m (a+u) := by
    refine (mul_le_mul_of_nonneg_left hx hc).trans ?_
    rw [mul_add,mul_left_comm c T,mul_comm (3*(D:ℝ)) T,mul_assoc T]
    exact add_le_add ((mul_le_mul_of_nonneg_right hl hm).trans_eq (by ring))
      (mul_le_mul_of_nonneg_left hr ht)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ha)
  rw [mul_comm x,← mul_assoc] at hy
  have hb := charge hw hu hv hq hT m a
  change angle m a u*y ≤ c*x+_ at hy
  refine hy.trans ((add_le_add he hb).trans ?_)
  have hf' : 0 ≤ bump D*T*gauge m (a+u) := by unfold bump;positivity
  have hh := mul_le_mul_of_nonneg_right ha hf'
  unfold bump at *
  linarith [mul_le_mul_of_nonneg_right ha hm]

end Erdos749.Canyon
