import Erdos749.SoundTariff

/-! A conditional estimate against old histories with a specified
prelist. Its hypothesis concerns the number of possible low words,
not the number of their high continuations. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

open Real (exp log)
variable {p M S h t c m C g b : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
    {K I : Type} [Fintype K] {T : K → Finset ℕ}
    {V : Finset I} {w : I → ℕ} {l : K → ℕ} {a : K → ZMod h}
    {U : K → Finset ℕ} {Y : I → K → Finset ℕ} {r : ℕ}

theorem History.light (H : History B M S h t m C T V w l a U Y)
    (hS : 0 < S) (hh : 0 < h) (hm : 0 < m) (hmh : m ≤ h)
    (hc : Nat.Coprime (M*S) h) (hn : ((M*(S*h):ℕ) : ZMod p) ≠ 0)
    (hf : Flat B (M*(S*h)) (S*h)) (hb : Trellis.Bound B B c)
    (hr : ∀ x, #(U x) ≤ r) (hg : 0 < g)
    (hw : (∑ i ∈ V, #(retained Y i) * w i) * r * g ≤ S*m*b) :
    tariff B T ≤ ↑(340*b*c) / (g:ℝ) := by
  rw [Nat.cast_mul]
  apply tariff_le hb hg
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hS hm)
  calc
    _ = ((∑ x, #(T x)) * (S*m)) * g := by ring
    _ ≤ ((∑ i ∈ V, #(retained Y i) * w i) * (340*r*#B)) * g :=
      Nat.mul_le_mul_right _ (H.count hS hh hmh hc hn hf hr)
    _ = ((∑ i ∈ V, #(retained Y i) * w i) * r * g) * (340 * #B) := by ring
    _ ≤ S*m*b * (340 * #B) := Nat.mul_le_mul_right _ hw
    _ = _ := by ring

/-- A common volume estimate from the aperture and a tilt bound suffice.
The row bound is not multiplied by the number of old levels. -/
theorem shelter [Fintype I] {n a0 : ℕ}
    (T : I → K → Finset ℕ) (t : I → ℕ) (l : K → ℕ)
    (hp : Nat.Coprime n p) (hn : 0 < n) (hb : Trellis.Bound B B c)
    (hc : 0 < c) (hw : 0 < a0)
    (hT : ∀ i x, Grouped B n (t i) (l x) a0 (T i x))
    (θ : I → ℝ) (ht : ∀ i, 0 ≤ θ i)
    (hm : ∀ i, ∃ d g : ℕ, 0 < g ∧ tariff B (T i) ≤ (d:ℝ)/g ∧ exp (θ i)*d ≤ g) :
    ∃ s : K → ZMod p, ∀ i, θ i * needed B (T i) (t i) s ≤
      1 + ↑(c*a0) * log (Fintype.card I) := by
  obtain ⟨s,hs⟩ := grouped_rotations T t l hp hn hb hc hw hT θ ht
  refine ⟨s,fun i => (hs i).trans (add_le_add_left ?_ _)⟩
  obtain ⟨d,g,hg,h₁,h₂⟩ := hm i
  calc
    _ ≤ (exp (θ i)-1) * (d/g) :=
      mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (ht i)))
    _ ≤ exp (θ i) * (d/g) := by gcongr; linarith
    _ ≤ 1 := by rw [← mul_div_assoc,div_le_one (by positivity)]; exact h₂

end Erdos749.Sound
