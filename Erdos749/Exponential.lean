import Erdos749.ProductWidth

open Finset Real Filter Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Width.Blocks

variable {F G : Finset ℕ} {q t i : ℕ}

/-!
A critical set needs exponentially many states in the number of digits.
Among finitely many equally spaced cuts, one has exponentially large
effective width, hence also large real rank and large rectangle cover.
-/

variable {C : ℝ} {s : ℕ}

lemma peak_cut (h : F.Nonempty) (ht : 0 < t) (hq : 0 < q)
    (hf : F ⊆ range (q^(t+1))) (hc : BoundedRep F C) (hC : C < (2:ℝ)^(t+1)) :
    ∃ i < t, (F.card:ℝ)^2 ≤ 4*(q:ℝ)^t*C * (2:ℝ)^(2^(t+1):ℕ) *
      (information F q (i+1)) ^ (t * 2^(t+1)) := by
  let f := fun i => information F q (i+1)
  have he : (range t).Nonempty := ⟨0,mem_range.mpr ht⟩
  obtain ⟨i,hi,hu⟩ := Finset.exists_mem_eq_sup' he f
  have hw (j) (hj : j < t) : information F q (j+1) ≤ f i :=
    (Finset.le_sup' f (mem_range.mpr hj)).trans_eq hu
  refine ⟨i,mem_range.mp hi,(product_majorant (w := fun _ => f i) h hq hf hc hC hw).trans_eq ?_⟩
  rw [prod_const,card_range,mul_pow,← pow_mul,← mul_assoc]

theorem positive_forces_exponential_width {A : Set ℕ} (ht : 0 < t)
    (hc : GlobalCap A C) (hC : C < (2:ℝ)^(t+1)) (hd : 0 < (A+A).lowerDensity) :
    ∃ d > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∃ i < t,
      d * (4:ℝ)^s ≤ effective (box A (4^(s*(t+1)))) (s*(i+1)) ^ (t * 2^(t+1)) := by
  let k := (2^(t+1):ℕ)
  let Y := 4 * (C+1) * (2:ℝ)^k
  let b := (A+A).lowerDensity / 2
  have hb : 0 < b := half_pos hd
  have hn := hc.nn
  have hy : 0 < Y := by unfold Y; positivity
  refine ⟨b/Y,div_pos hb hy,?_⟩
  have hlim : Tendsto (fun s : ℕ => 4^(s*(t+1)) : ℕ → ℕ) atTop atTop := by
    refine (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 4)).comp ?_
    exact tendsto_atTop_mono (f := fun s : ℕ => s) (fun s => Nat.le_mul_of_pos_right _ (by omega))
      tendsto_id
  filter_upwards [hlim.eventually (density_margin (half_lt_self hd))] with s hs
  let F := box A (4^(s*(t+1)))
  let q := (4:ℕ)^s
  have he : 4^(s*(t+1)) = q^(t+1) := pow_mul 4 s (t+1)
  have hq : 0 < q := by unfold q; positivity
  have h₁ : b*(q:ℝ)^(t+1) ≤ (F.card:ℝ)^2 := by
    refine le_trans ?_ (hs.trans (sumset_upper A _))
    simp only [he,Nat.cast_pow,b,le_refl]
  have hp : F.Nonempty := by
    by_contra! he'
    have hp : 0 < (F.card:ℝ)^2 := lt_of_lt_of_le (by positivity) h₁
    simp [he'] at hp
  have hf : F ⊆ range (q^(t+1)) := by rw [← he]; exact box_range _ _
  obtain ⟨i,hi,h₂⟩ := peak_cut hp ht hq hf (hc.box _) hC
  refine ⟨i,hi,?_⟩
  have hz : (q:ℝ) = 4^s := by simp [q]
  rw [← hz,div_mul_eq_mul_div,div_le_iff₀ hy]
  have hw := (info_pos hp q (i+1)).le
  have h₃ : b*(q:ℝ)^(t+1) ≤ 4*(q:ℝ)^t*(C+1)*2^k *
      information F q (i+1) ^ (t*k) := by
    refine (h₁.trans h₂).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (by norm_num : (0:ℝ) ≤ 1)) (by positivity)) (by positivity)) (pow_nonneg hw _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (q:ℝ)^t by positivity)
  have hx : information F q (i+1) = effective F (s*(i+1)) := info_base F s (i+1)
  rw [hx,pow_succ] at h₃
  change _ ≤ (q:ℝ)^t * (effective F (s*(i+1)) ^ (t*k) * (4*(C+1)*2^k))
  linarith only [h₃]

theorem positive_forces_exponential_rank {A : Set ℕ} (ht : 0 < t)
    (hc : GlobalCap A C) (hC : C < (2:ℝ)^(t+1)) (hd : 0 < (A+A).lowerDensity) :
    ∃ d > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∃ i < t,
      d * (4:ℝ)^s ≤ (cutRank (box A (4^(s*(t+1)))) (s*(i+1)) : ℝ) ^ (t * 2^(t+1)) := by
  obtain ⟨d,hp,h⟩ := positive_forces_exponential_width ht hc hC hd
  refine ⟨d,hp,?_⟩
  filter_upwards [h] with s hs
  obtain ⟨i,hi,he⟩ := hs
  refine ⟨i,hi,he.trans (pow_le_pow_left₀ ?_ (effective_le_rank _ _) _)⟩
  exact sum_nonneg fun x hx => (localWeight_pos _ hx).le

end Erdos749.Width.Blocks
