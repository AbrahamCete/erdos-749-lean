import Erdos749.Pressure
import Erdos749.DataFive
import Erdos749.DataSeven
import Erdos749.Obstruction

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Angular

/-!
Density, payment and large-value consequences of the split-angle certificates.
The quantifier over A in the finite inequalities is inside the eventual N.
-/

variable {d : Data} {g M : ℕ} {A : Set ℕ}

/-- The exact density ceiling certified by d for eventual ordered cap 2g+1. -/
def ceiling (d : Data) (g : ℕ) := (d.cost:ℝ) / (4 * g * d.scale)

lemma ceiling_price (h : d.Limited g M) {p : ℝ} (hp : ceiling d g < p) :
    (d.cost:ℝ) < 4 * g * p * d.scale := by
  have hs : 0 < (d.scale:ℝ) := by exact_mod_cast h.valid.sp
  have hg := h.valid.gt
  unfold ceiling at hp
  linarith only [(div_lt_iff₀ (by positivity : 0 < 4 * (g:ℝ) * d.scale)).mp hp]

theorem payment (h : d.Limited g M) (ha : ∀ᶠ n in atTop, sumRep A n ≤ 2*g+1) :
    LogUpper (logPayment A g) ((d.cost:ℝ)/d.scale) := by
  have hz : ∀ᶠ n in atTop, penalty g (sumRep A n) / den n ≤ (0:ℝ) := by
    filter_upwards [ha] with n hn
    rw [penalty, ite_eq_right (by omega), zero_div]
  obtain ⟨B,hB⟩ := eventual_sum_le hz
  have hs : 0 < (d.scale:ℝ) := by exact_mod_cast h.valid.sp
  let k := 1 + 1/(M:ℝ)
  intro b hb
  obtain ⟨p,hp,hp'⟩ := exists_between hb
  filter_upwards [pressure_uniform h ((div_lt_iff₀ hs).mp hp),
    log_tendsto.eventually_gt_atTop (k*B/(b-p))] with N ht hl
  have he : logPenalty A g N ≤ B := by simpa [logPenalty] using hB N
  have hx : logPayment A g N - k * logPenalty A g N ≤ p * log (pt N) := ht A
  linarith only [hx,mul_le_mul_of_nonneg_left he (by unfold k; positivity : 0 ≤ k),
    (div_lt_iff₀ (sub_pos.mpr hp')).mp hl]

theorem cap (h : d.Limited g M) (ha : ∀ᶠ n in atTop, sumRep A n ≤ 2*g+1) :
    (A+A).lowerDensity ≤ ceiling d g ∧ upperLogDensity (A+A) ≤ ceiling d g := by
  have hs : 0 < (d.scale:ℝ) := by exact_mod_cast h.valid.sp
  have hg := h.valid.gt
  have ht : LogUpper (harmonic (A+A)) (ceiling d g) := by
    intro b hb
    filter_upwards [payment h ha _ ((div_lt_iff₀ hs).mpr (ceiling_price h hb))] with N hn
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(g:ℝ))
    linarith only [logPayment_dominates A g N, hn]
  exact ⟨ht.density (div_nonneg (cost_nn _) (by positivity)), ht.limsup (harmonic_nn _)⟩

lemma ceiling_lt (h : d.Limited g M) {p : ℤ}
    (hp : 1000 * d.cost < p * (4 * g * d.scale)) :
    ceiling d g < (p:ℝ) / 1000 := by
  have hs : 0 < (d.scale:ℝ) := by exact_mod_cast h.valid.sp
  have hg := h.valid.gt
  have hx : (1000:ℝ) * d.cost < p * (4 * g * (d.scale:ℝ)) := by exact_mod_cast hp
  unfold ceiling
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hx]

theorem five_price : ceiling Five.witness 2 < 747/1000 := by
  simpa only [Int.cast_ofNat] using ceiling_lt Five.limited (p := 747) Five.price

theorem seven_price : ceiling Seven.witness 3 < 993/1000 := by
  simpa only [Int.cast_ofNat] using ceiling_lt Seven.limited (p := 993) Seven.price

def fiveBound : ℝ := 149370817182564938988879219278360573001 / 199995733007367001860593067113735263420

theorem five_exact : ceiling Five.witness 2 = fiveBound := by
  have hc : Five.witness.cost = 597483268730259755955516877113442292004 := by decide +kernel
  have hs : Five.witness.scale = 99997866503683500930296533556867631710 := rfl
  norm_num [ceiling,fiveBound,hc,hs]

def sevenBound : ℝ := 297868678135529512732036435854499692713 / 299984495455249289918477765585612715129

theorem seven_exact : ceiling Seven.witness 3 = sevenBound := by
  have hc : Seven.witness.cost = 1191474712542118050928145743417998770852 := by decide +kernel
  have hs : Seven.witness.scale = 99994831818416429972825921861870905043 := rfl
  norm_num [ceiling,sevenBound,hc,hs]

theorem uniform_support (h : d.Limited g M) {p : ℝ} (hp : ceiling d g < p) :
    ∀ᶠ N in atTop, ∀ A : Set ℕ,
    4 * g * (1 - p) * log (pt N) ≤
      4 * g * harmonic (A+A)ᶜ N + (1 + 1/(M:ℝ)) * logPenalty A g N := by
  obtain ⟨b,hb,hb'⟩ := exists_between hp
  filter_upwards [pressure_uniform h (ceiling_price h hb),
    log_tendsto.eventually_gt_atTop (1/(p-b))] with N hn hl A
  have hw := hn A
  unfold pressure at hw
  have hx : 0 ≤ 4 * (g:ℝ) := by positivity
  linarith only [hw,logPayment_dominates A g N,congrArg (fun t => 4 * (g:ℝ) * t)
    (complement_harmonic (A+A) N),mul_le_mul_of_nonneg_left (harmonic_ge N) hx,
    mul_le_mul_of_nonneg_left ((div_lt_iff₀ (sub_pos.mpr hb')).mp hl).le hx]

theorem uniform_rewards {p : ℝ} (hp : sevenBound < p) :
    ∀ᶠ N in atTop, ∀ A : Set ℕ,
    12 * harmonic (A+A) N + 4 * harmonic (level A 4) N ≤
      12 * p * log (pt N) + (1001/1000) * logPenalty A 3 N := by
  rw [← seven_exact] at hp
  filter_upwards [pressure_uniform Seven.limited (ceiling_price Seven.limited hp)] with N hn A
  have hw := hn A
  unfold pressure at hw
  push_cast at hw
  linarith only [hw, reward_three A N]

end Erdos749.Angular

namespace Erdos749

/-- Eventual ordered cap five forces both densities below 0.747. -/
theorem cap_five_angular {A : Set ℕ} (h : ∀ᶠ n in atTop, sumRep A n ≤ 5) :
    (A+A).lowerDensity ≤ Angular.fiveBound ∧
    upperLogDensity (A+A) ≤ Angular.fiveBound ∧ Angular.fiveBound < 747/1000 := by
  rw [← Angular.five_exact]
  exact ⟨(Angular.cap Angular.Five.limited h).1,(Angular.cap Angular.Five.limited h).2,
    Angular.five_price⟩

/-- Eventual ordered cap seven forces both densities below 0.993. -/
theorem cap_seven_angular {A : Set ℕ} (h : ∀ᶠ n in atTop, sumRep A n ≤ 7) :
    (A+A).lowerDensity ≤ Angular.sevenBound ∧
    upperLogDensity (A+A) ≤ Angular.sevenBound ∧ Angular.sevenBound < 993/1000 := by
  rw [← Angular.seven_exact]
  exact ⟨(Angular.cap Angular.Seven.limited h).1,(Angular.cap Angular.Seven.limited h).2,
    Angular.seven_price⟩

theorem near_full_eight {A : Set ℕ} {ε : ℝ} (he : ε ≤ 7/1000)
    (h : 1 - ε ≤ (A+A).lowerDensity) : ∃ᶠ n in atTop, 8 ≤ sumRep A n := by
  intro hn
  obtain ⟨ha,_,hb⟩ := cap_seven_angular (A := A) (hn.mono fun _ hi => by omega)
  linarith only [ha,hb,h,he]

/-- Every set, including finite ones: weighted holes plus the tail r ≥ 6. -/
theorem hole_six :
    ∀ᶠ N in atTop, ∀ A : Set ℕ,
    (253/125) * log (pt N) ≤ 8 * harmonic (A+A)ᶜ N + (101/100) * logPenalty A 2 N := by
  filter_upwards [Angular.uniform_support Angular.Five.limited Angular.five_price] with N h A
  have hh := h A
  push_cast at hh
  linarith only [hh]

/-- Every set: holes and the weighted tail above seven pay for both
a fixed positive logarithmic cost and the numbers represented four times. -/
theorem hole_eight :
    ∀ᶠ N in atTop, ∀ A : Set ℕ,
    (21/250) * log (pt N) + 4 * harmonic (level A 4) N ≤
      12 * harmonic (A+A)ᶜ N + (1001/1000) * logPenalty A 3 N := by
  obtain ⟨p,hp,hp'⟩ := exists_between (show Angular.sevenBound < 993/1000 by
    rw [← Angular.seven_exact]; exact Angular.seven_price)
  filter_upwards [Angular.uniform_rewards hp,
    log_tendsto.eventually_gt_atTop (1/(993/1000-p))] with N h hl A
  linarith only [h A,complement_harmonic (A+A) N,harmonic_ge N,
    (div_lt_iff₀ (sub_pos.mpr hp')).mp hl]

end Erdos749
