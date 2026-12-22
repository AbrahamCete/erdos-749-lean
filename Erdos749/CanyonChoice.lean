import Erdos749.CanyonTail
import Erdos749.CanyonPairs

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

/-! Each test can have its own range, cap, target, tilt and cutoff.
Choosing just one turn table simultaneously for all of them is essential. -/

variable {I Ω : Type} [Fintype I] [Fintype Ω] [Nonempty Ω]

lemma simultaneous (f : I → Ω → ℝ) (b d θ : I → ℝ)
    (hb : ∀ i, 0 < b i) (ht : ∀ i, 0 ≤ θ i) (hf : ∀ i, Light (f i) (b i) (d i)) :
    ∃ w, ∀ i, θ i * f i w ≤ (exp (θ i)-1)*d i + b i * log (Fintype.card I) := by
  let r (w : Ω) (i : I) := (θ i * f i w - (exp (θ i)-1)*d i)/b i
  have hh (i : I) : (𝔼 w, exp (r w i)) ≤ 1 := by
    simp only [r,sub_div,Real.exp_sub,← expect_div]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by rw [one_mul]; exact hf i _ (ht i))
  obtain ⟨w,hw⟩ := Beacon.prefer (fun _ => 0) r hh
  simp only [zero_add,Real.exp_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at hw
  refine ⟨w,fun i => ?_⟩
  let : Nonempty I := ⟨i⟩
  have hl : r w i ≤ log (Fintype.card I) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr
      ((single_le_sum (f:=fun a => exp (r w a)) (fun _ _ => (Real.exp_pos _).le)
        (mem_univ i)).trans hw)
  unfold r at hl
  rw [div_le_iff₀ (hb i),mul_comm _ (b i),sub_le_iff_le_add,add_comm] at hl
  exact hl

variable [NeZero P] [NeZero R]

lemma lamp (X : Finset (ZMod P)) (D : Finset (ZMod R)) (Y : Finset ℕ) (z : ℕ)
    {b : ℝ} (hb : 0 < b) (h : ∀ x, loadAt Y (wanted P z) x ≤ b) :
    Light (fun w => left (wheel X D w) Y z) b (left X Y z * (D.card / (R:ℝ))) := by
  let H (y : ℕ) := high P R (wanted (P*R) z y)
  have he (w : ZMod P → ZMod R) :
      left (wheel X D w) Y z = hits Y (fun y => (wanted P z y,H y)) (attachRows X D w) := by
    unfold left hits
    apply sum_congr rfl
    intro y _
    have hh : wanted (P*R) z y ∈ wheel X D w ↔
        (wanted P z y,H y) ∈ attachRows X D w := by
      rw [in_wheel]
      simp only [H,wanted,low_back]
    simp only [hh]
  simp only [he]
  have hh := rows_light (H:=H) (D:=X) (T:=D) hb (fun a _ => load_gain.trans (h a))
  rw [ZMod.card] at hh
  convert hh using 1
  rfl

lemma rotate (X : I → Finset (ZMod P)) (D : I → Finset (ZMod R))
    (Y : I → Finset ℕ) (z : I → ℕ) (b θ : I → ℝ)
    (hb : ∀ i, 0 < b i) (ht : ∀ i, 0 ≤ θ i)
    (h : ∀ i x, loadAt (Y i) (wanted P (z i)) x ≤ b i) :
    ∃ w : ZMod P → ZMod R, ∀ i,
      θ i * left (wheel (X i) (D i) w) (Y i) (z i) ≤
        (exp (θ i)-1) * (left (X i) (Y i) (z i) * ((D i).card / (R:ℝ))) +
          b i * log (Fintype.card I) :=
  simultaneous _ b _ θ hb ht fun i => lamp _ _ _ _ (hb i) (h i)

end Erdos749.Canyon
