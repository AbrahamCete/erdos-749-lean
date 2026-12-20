import Erdos749.LocalizeProfile

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! A single scalar slack for each coverage inequality. -/

variable {a : Coin} {δ : ℝ} {K : ℕ}

def slackAt (K : ℕ) (δ : ℝ) (n : ℕ) := if n < 2*K then 1 else 165*δ

lemma slack_sum (N K : ℕ) (hδ : 0 ≤ δ) :
    ∑ n ∈ range N, slackAt K δ n ≤ 2*(K:ℝ) + 165*δ*N := by
  calc
    _ ≤ ∑ n ∈ range N, ((if n < 2*K then (1:ℝ) else 0) + 165*δ) := by
      exact sum_le_sum fun n _ => by unfold slackAt; split <;> linarith
    _ ≤ _ := by
      have hh : (range N).filter (· < 2*K) = range (min N (2*K)) := by ext; simp
      rw [sum_add_distrib,sum_boole,hh,card_range,sum_const,card_range,nsmul_eq_mul]
      have ht : ((min N (2*K):ℕ):ℝ) ≤ 2*K := by exact_mod_cast min_le_right _ _
      linarith

lemma fitted (hδ : 0 < δ) (hd : δ ≤ 1/512) (hk : 16 ≤ K * δ^4) :
    ∃ a : Coin, Fits a δ ∧ Ready a (slackAt K δ) ∧
      ∀ n ≥ 2*K, 2-128*δ ≤ a.total n := by
  obtain ⟨a,ha,hp,ht⟩ := smoothed hδ hd hk
  refine ⟨a,ha,⟨ha.priced hp,fun n => ?_⟩,ht⟩
  obtain ⟨v,hv,he⟩ := ha.mask n
  refine ⟨v,hv,?_⟩
  unfold slackAt
  split_ifs with hn
  · rw [← v.const 1]
    exact hv.1.mono fun F _ => by unfold vacant; split <;> norm_num
  · exact he.le.trans (ha.loss (ht _ (by omega)))

lemma parameters {N : ℕ} (hN : 512^5 ≤ N) :
    ∃ δ : ℝ, ∃ K : ℕ, 0 < δ ∧ δ ≤ 1/512 ∧ 16 ≤ K * δ^4 ∧
      ∑ n ∈ range N, slackAt K δ n ≤ 199*(N:ℝ)^(4/5:ℝ) := by
  let R := (N:ℝ)^(1/5:ℝ)
  have he : R^5 = N := by
    unfold R
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hh : 512 ≤ R := by
    apply le_of_pow_le_pow_left₀ (by norm_num) (n := 5) (by unfold R; positivity)
    rw [he]
    exact_mod_cast hN
  have hr : 0 < R := by linarith
  let K := ⌊16*R^4⌋₊+1
  have hK : 16*R^4 ≤ (K:ℝ) := by
    simpa [K] using (Nat.lt_floor_add_one (16*R^4)).le
  have hu : (K:ℝ) ≤ 16*R^4+1 := by
    simpa [K] using add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 16*R^4)) 1
  refine ⟨1/R,K,by positivity,one_div_le_one_div_of_le (by norm_num) hh,?_,
    (slack_sum N K (by positivity)).trans ?_⟩
  · rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact hK
  · have hu' : R^4 = (N:ℝ)^(4/5:ℝ) := by
      unfold R
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have hn' : 165*(1/R)*(N:ℝ) = 165*R^4 := by rw [← he]; field_simp
    rw [← hu',hn']
    have hh' := one_le_pow₀ (by linarith : 1 ≤ R) (n := 4)
    linarith

end Erdos749.Moment.Localize
