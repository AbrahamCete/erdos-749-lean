import Erdos749.ZenithRows
import Erdos749.SextetSchur

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


variable {f g : V → V → ℝ} {x y t : ℝ}

/-- Schur price for the absolute bilinear form. -/
def Price (a : Coin) (N : ℕ) (f : V → V → ℝ) (x : ℝ) :=
  ∀ C G : Finset V, C ⊆ six N → G ⊆ six N → ∀ b c : M, ∀ t : ℝ, 0 ≤ t →
    2*t*(∑ X ∈ C, ∑ Y ∈ G, |b X*c Y| * f X Y) ≤
      x*(norm2 a C b + t^2*norm2 a G c)

lemma Price.add (h : Price a N f x) (hg : Price a N g y) :
    Price a N (fun X Y => f X Y + g X Y) (x+y) := by
  intro C G hc hG b c t ht
  simp only [mul_add,mul_sum,sum_add_distrib]
  have h1 := h C G hc hG b c t ht
  have h2 := hg C G hc hG b c t ht
  simp only [mul_add,mul_sum] at h1 h2
  linarith only [h1,h2]

lemma Price.mono (h : Price a N f x) (hh : ∀ X Y, g X Y ≤ f X Y) (he : x ≤ y) :
    Price a N g y := by
  intro C G hc hG b c t ht
  have h1 := norm2_nn a C b
  have h2 := norm2_nn a G c
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity))
  apply le_trans _ (h C G hc hG b c t ht)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun X _ => sum_le_sum fun Y _ =>
    mul_le_mul_of_nonneg_left (hh X Y) (abs_nonneg _)

lemma weigh (hf : ∀ X Y, 0 ≤ f X Y)
    (hu : ∀ X ∈ six N, ∀ G ⊆ six N, ∑ Y ∈ G, f X Y ≤ x*K^7*wt a X)
    (hv : ∀ Y ∈ six N, ∀ C ⊆ six N, ∑ X ∈ C, f X Y ≤ y*K^7*wt a Y)
    (hk : 0 < K) (hp : 0 < κ) (hx : x ≤ κ*γ) (hy : κ*y ≤ γ) :
    Price a N f (γ*K^7) := by
  intro C G hc hg b c t _
  have hh := two_rows hf (fun X hX => hu X (hc hX) G hg) (fun Y hY => hv Y (hg hY) C hc)
    b c (κ*t)
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,show κ*(2*t) = 2*(κ*t) by ring]
  apply hh.trans
  have h1 := norm2_nn a C b
  have h2 := norm2_nn a G c
  have hs : 0 ≤ K^7*norm2 a C b := by positivity
  have ht : 0 ≤ κ*t^2*K^7*norm2 a G c := by positivity
  linarith only [mul_le_mul_of_nonneg_right hx hs,mul_le_mul_of_nonneg_right hy ht]

lemma Capacity.norm (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S) :
    Price a N (pay a R S ordinary) (1*K^7) := by
  apply weigh (κ := 1) (x := 1) (y := 1) (pay_nn a R S ordinary)
    (fun _ hx _ hc => h.normal_row hr hs hx hc) _ h.kp zero_lt_one (by norm_num) (by norm_num)
  intro Y hy C hc
  apply le_trans _ (h.normal_row hr hs hy hc)
  refine sum_le_sum fun X _ => le_of_eq ?_
  unfold pay
  rw [flip X Y,symmetric a R S X Y]

lemma Capacity.spark (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (ht : 0 < τ) (hρ : ρ ≤ τ^2) : Price a N (pay a R S rare) (τ*K^7) :=
  weigh (κ := τ) (x := ρ) (y := 1) (pay_nn a R S rare)
    (fun _ hx _ hc => h.rare_row hr hs hx hc)
    (fun _ hx _ hc => h.rare_col hr hs hx hc) h.kp ht (by rwa [← sq]) (by simp)

lemma Capacity.high (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (ht : 0 < τ) (hm : σ^2*Ω ≤ τ^2) :
    Price a N (pay a R S double) (τ*K^7) := by
  have ho := h.op
  apply weigh (κ := τ/Ω) (x := σ^2) (y := Ω) (pay_nn a R S double)
    (fun _ hx _ hc => h.double_row hr hs hx hc)
    (fun _ hx _ hc => h.double_col hr hs hx hc) h.kp (by positivity)
  · rwa [div_mul_eq_mul_div,le_div_iff₀ ho,← sq]
  rw [div_mul_cancel₀ _ ho.ne']

lemma Capacity.low (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (ht : 0 < τ) (hm : σ^2*Ω ≤ τ^2) :
    Price a N (fun X Y => pay a R S double Y X) (τ*K^7) := by
  have ho := h.op
  apply weigh (κ := Ω/τ) (x := Ω) (y := σ^2) (fun X Y => pay_nn a R S double Y X)
    (fun _ hx _ hc => h.double_col hr hs hx hc)
    (fun _ hx _ hc => h.double_row hr hs hx hc) h.kp (by positivity)
  · rw [div_mul_cancel₀ _ ht.ne']
  rwa [div_mul_eq_mul_div,div_le_iff₀ ht,mul_comm Ω,← sq]

end Erdos749.Moment.Zenith
