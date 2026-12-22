import Erdos749.AshMean

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Independent letters along one coordinate of the CRT grid.
A nonzero slope makes a random linear combination uniform.
-/

open Fintype (card)

def dot (w : Fin k → Fin d → ZMod p) (a : Fin k → ZMod p)
    (x : Fin k → Fin d) : ZMod p := ∑ i, a i * w i (x i)

variable [Fact p.Prime] {w : Fin k → Fin d → ZMod p}

lemma change_at (w : Fin k → Fin d → ZMod p) (a : Fin k → ZMod p)
    (u : ZMod p) (i : Fin k) (x : Fin k → Fin d) :
    dot w (a + Pi.single i u) x = dot w a x + u * w i (x i) := by
  simp [dot,add_mul,sum_add_distrib,Pi.single_apply,ite_mul]

lemma uniform (hw : ∀ i, Function.Injective (w i)) {x y : Fin k → Fin d}
    (hne : y ≠ x) :
    (𝔼 a, lamp (dot w a y) (dot w a x)) = 1/(card (ZMod p):ℝ) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let β := w i (y i) - w i (x i)
  have hb : β ≠ 0 := sub_ne_zero.mpr (fun hh => hi (hw i hh))
  let f := fun a => lamp (dot w a y) (dot w a x)
  have hf (a : Fin k → ZMod p) : (𝔼 u : ZMod p, f (a + Pi.single i u)) =
      1/(card (ZMod p):ℝ) := by
    refine Eq.trans ?_ (point (0 : ZMod p))
    apply Fintype.expect_equiv ((Equiv.mulRight₀ β hb).trans
      (Equiv.addRight (dot w a y - dot w a x)))
    intro u
    simp only [f, lamp, change_at]
    change (if _ then (1:ℝ) else 0) = if 0 = u*β + (dot w a y - dot w a x) then 1 else 0
    apply if_congr _ rfl rfl
    simp only [β, mul_sub]
    constructor <;> intro he <;> linear_combination -he
  have he (u : ZMod p) : (𝔼 a : Fin k → ZMod p, f (a + Pi.single i u)) = 𝔼 a, f a :=
    Fintype.expect_equiv (Equiv.addRight (Pi.single i u : Fin k → ZMod p)) _ _ (fun _ => rfl)
  change (𝔼 a, f a) = _
  calc
    _ = 𝔼 u : ZMod p, 𝔼 a : Fin k → ZMod p, f (a + Pi.single i u) := by
      simp only [he,expect_const univ_nonempty]
    _ = _ := by rw [expect_comm];simp only [hf,expect_const univ_nonempty]

lemma together (hw : ∀ i, Function.Injective (w i)) (x y : Fin k → Fin d) :
    (𝔼 a, lamp (dot w a y) (dot w a x)) ≤
      1/(card (ZMod p):ℝ) + lamp x y := by
  by_cases hh : y = x
  · subst y
    simp only [lamp,ite_true,expect_const univ_nonempty]
    exact le_add_of_nonneg_left (by positivity)
  rw [uniform hw hh,lamp,ite_eq_right (Ne.symm hh),add_zero]

theorem slopes [NeZero d] (hw : ∀ i, Function.Injective (w i)) :
    (𝔼 a, bias (dot w a)) ≤ 1/(d:ℝ)^k := by
  simp only [collision,expect_sub_distrib,expect_const univ_nonempty]
  rw [expect_comm]
  have ht (x : Fin k → Fin d) :
      (𝔼 a, 𝔼 y, lamp (dot w a y) (dot w a x)) ≤
        1/(card (ZMod p):ℝ) + 1/(d:ℝ)^k := by
    rw [expect_comm]
    have hh := expect_le_expect (s:=univ) (fun y _ => together hw x y)
    simpa only [expect_add_distrib,expect_const univ_nonempty,point,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hh
  exact sub_le_iff_le_add'.mpr (expect_le univ_nonempty (fun x _ => ht x))

end Erdos749.Ash
