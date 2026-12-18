import Erdos749.MixedSelf

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
A finite budget test. Its entropy and self-collision costs are kept
separate so that it applies both in the polynomial and logarithmic
regimes.
-/

variable {M k s q b : ℕ} {F : Finset ℕ}

lemma exp_compare {m l : ℕ} (hm : M ≤ 2^m) {x : ℝ} (hx : ((m*l+2:ℕ) : ℝ) ≤ x) :
    (M:ℝ)^l * exp (-x) ≤ 1/4 := by
  have he : (2:ℝ) ≤ exp 1 := by simpa [one_add_one_eq_two] using add_one_le_exp (1:ℝ)
  have hc : (M:ℝ)^l*4 ≤ exp x := by
    calc
      _ ≤ ((2:ℝ)^m)^l*4 := by gcongr; exact_mod_cast hm
      _ = 2^(m*l+2) := by rw [pow_add,pow_mul]; norm_num
      _ ≤ (exp 1)^(m*l+2) := by gcongr
      _ ≤ exp x := by rw [← exp_nat_mul,mul_one]; exact exp_le_exp.mpr hx
  rw [exp_neg,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (exp_pos x) (by norm_num : (0:ℝ)<4)).mpr (by simpa)

lemma self_compare (hq : 0 < q) (hb : 16*M*(2*M*k^2)^b ≤ q^(2*b)) :
    4*M*(2*(M:ℝ))^b*((k:ℝ)/q)^(2*b) ≤ 1/4 := by
  have h : 16*(M:ℝ)*(2*M*k^2)^b ≤ (q:ℝ)^(2*b) := by exact_mod_cast hb
  rw [div_pow,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<4)).mpr
  rw [one_mul]
  rw [mul_pow (2*(M:ℝ)),← pow_mul] at h
  convert h using 1
  ring

/-- All the k*s-element light sets are simultaneously obstructed.
The history also obeys deterministic size and self-count bounds. -/
def good (M k s q b : ℕ) (B : ℝ) (D : Finset ℕ) :=
  D ⊆ range (2*M) ∧ q*D.card ≤ 8*M*k ∧ (∀ n, ways D D n ≤ 2*b) ∧
  ∀ F ⊆ range M, F.card = k*s → Width.addEnergy F ≤ B*(F.card : ℝ)^2 →
    ∃ n : Fin M, k ≤ ways D F (M+n.val)

theorem choice {B : ℝ} {m : ℕ}
    (hp : 0 < M) (hk : 0 < k) (hs : 0 < s) (hq : 0 < q) (hb : 0 ≤ B)
    (hm : M ≤ 2^m) (ha : 4*budget k s q B*((m*(k*s)+2 : ℕ) : ℝ) ≤ M)
    (ht : 16*M*(2*M*k^2)^b ≤ q^(2*b)) :
    ∃ D, good M k s q b B D := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let price (D : Finset ℕ) := flag (defect M k s B D) + flag (heavy b D) +
    ((q:ℝ)/(8*M*k))*D.card
  have hcost :
      (univ.expect fun w : Mask (Space k M) q => price (history w)) < 1 := by
    have h₁ := (failure (q := q) hp hk hs hb).trans <| exp_compare hm <|
      (le_div_iff₀' (by have := budget_pos hb hk s hq; positivity)).mpr ha
    have h₂ := (self_failure (q := q) (M := M) (b := b) (k := k)).trans <|
      self_compare hq ht
    have h₃ : (q:ℝ)/(8*M*k) * (univ.expect fun w : Mask (Space k M) q =>
        ((history w).card : ℝ)) ≤ 1/4 := by
      refine (mul_le_mul_of_nonneg_left history_mean (by positivity)).trans ?_
      apply le_of_eq
      field_simp
      ring
    simp only [price,expect_add_distrib,← mul_expect]
    linarith
  obtain ⟨w,hw⟩ : ∃ w : Mask (Space k M) q, price (history w) < 1 := by
    by_contra! h
    apply hcost.not_ge
    simpa only [expect_const univ_nonempty] using
      expect_le_expect (s := univ) (f := fun _ => (1:ℝ)) (fun w _ => h w)
  let D := history w
  have h : price D < 1 := hw
  unfold price at h
  have h₁ := flag_nn (defect M k s B D)
  have h₂ := flag_nn (heavy b D)
  have h₃ : 0 ≤ (q:ℝ)/(8*M*k)*D.card := by positivity
  refine ⟨D,history_range w,?_,?_,?_⟩
  · have hc : (q:ℝ)/(8*M*k)*D.card ≤ 1 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),one_mul] at hc
    exact_mod_cast hc
  · intro n
    by_contra! hn
    rw [flag_one (show heavy b D from ⟨n,hn⟩)] at h
    linarith
  · intro F hF hL hE
    by_contra! hn
    have hd : defect M k s B D :=
      ⟨F,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hF,hL⟩,hE⟩,hn⟩
    rw [flag_one hd] at h
    linarith

end Erdos749.Mixed
