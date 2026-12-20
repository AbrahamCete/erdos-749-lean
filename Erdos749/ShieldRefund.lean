import Erdos749.ShieldTrim

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa Erdos749.Moment.Prism
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Shield

/-! First sample the diagonal and unused vertices. The conditional
multiplier of every four-hit marginal is zero when the diagonal
occurs, and otherwise compensates it to its original mean one half. -/

open Exposure
variable {a : Coin} {n N : ℕ} {δ : ℝ} {F X : V}

def D (n : ℕ) : M := fun F => Moment.diag n F
def refund (a : Coin) (n : ℕ) (F : V) :=
  (1-D n F) / (2*(1-midProb a n))

def Regular (a : Coin) (n N : ℕ) (F : V) :=
  F ⊆ free n N ∧ ∀ i ∈ F, a.p i ≠ 0

lemma regular (a : Coin) (n N : ℕ) : (Draw.coin a (free n N)).On (Regular a n N) := by
  intro f hf
  rw [Draw.coin_E,Coin.E]
  refine sum_nonneg fun F hF => ?_
  by_cases hh : ∀ i ∈ F, a.p i ≠ 0
  · exact mul_nonneg (a.wt_pos _ _) (hf F ⟨mem_powerset.mp hF,hh⟩)
  push Not at hh
  obtain ⟨i,hi,he⟩ := hh
  rw [Coin.wt,prod_eq_zero hi he,zero_mul,zero_mul]

lemma mid_clear (he : n%2=0) (hX : X ⊆ slots n) : n/2 ∉ ends n X := by
  intro h
  rcases mem_union.mp h with h|h
  · have := (slot _ _).mp (hX h)
    omega
  obtain ⟨i,hi,hh⟩ := mem_image.mp h
  have := (slot _ _).mp (hX hi)
  omega

lemma diag_read (hX : X ⊆ slots n) (F : V) :
    Moment.diag n (combine n (X,X) F) = Moment.diag n F := by
  change Moment.diag n (ends n X ∪ F) = _
  by_cases he : n%2=0
  · simp [Moment.diag,he,mid_clear he hX]
  simp [Moment.diag,he]

lemma diag_mean (a : Coin) (hn : n < N) :
    (Draw.coin a (free n N)).E (D n) = midProb a n := by
  by_cases he : n%2=0
  · have hm : {n/2} ⊆ free n N := singleton_subset_iff.mpr (mem_sdiff.mpr
      ⟨mem_range.mpr (by omega),mid_clear he (Subset.refl _)⟩)
    have hh : D n = query {n/2} := by
      ext F
      simp only [D,Moment.diag,query,he,true_and,singleton_subset_iff]
      split <;> norm_num
    rw [hh,coin_match 1 _ _ _ hm (by simp),prod_singleton,midProb,ite_eq_left he]
  have hh : D n = fun _ => 0 := by ext; simp [D,Moment.diag,he]
  rw [hh,Draw.const,midProb,ite_eq_right he]

lemma Profile.dsmall (h : Profile a δ) (n) : midProb a n ≤ 1/2 := by
  have := h.small
  have := h.pos
  unfold midProb
  split <;> nlinarith [h.tiny (n/2)]

lemma refund_ok (h : Profile a δ) (n F) : refund a n F ∈ Set.Icc (0:ℝ) 1 := by
  have hp := h.dsmall n
  have hd : 0 ≤ 1-D n F ∧ 1-D n F ≤ 1 := by
    unfold D Moment.diag
    split <;> norm_num
  have hh : 0 < 2*(1-midProb a n) := by linarith
  exact ⟨div_nonneg hd.1 hh.le,(div_le_iff₀ hh).mpr (by linarith only [hp,hd.2])⟩

lemma refund_mean (h : Profile a δ) (hn : n < N) :
    (Draw.coin a (free n N)).E (refund a n) = 1/2 := by
  have he : refund a n = (2*(1-midProb a n))⁻¹ • ((fun _ => (1:ℝ)) - D n) := by
    ext F
    simp [refund,div_eq_inv_mul]
  have hp : 0 < 1-midProb a n := by linarith [h.dsmall n]
  rw [he,map_smul,map_sub,Draw.unit,diag_mean _ hn,smul_eq_mul]
  field_simp

lemma conditional (h : Profile a δ) (hf : Regular a n N F) :
    ∃ v, Flexible a n (refund a n F) v ∧ v.E vacant ≤ slack a δ n := by
  by_cases hh : a.total n ≤ 1/2
  · obtain ⟨v,hv⟩ := choose_top h hh (refund_ok h n F)
    refine ⟨v,hv,?_⟩
    rw [slack,ite_eq_right (show ¬ 2-128*δ ≤ a.total n by linarith [h.small]),← v.const 1]
    exact hv.1.mono fun X _ => by unfold vacant; split <;> norm_num
  have he : midProb a n = 0 ∧ D n F = 0 := by
    by_cases h₁ : n%2=0
    · have hp : a.p (n/2)=0 := by
        by_contra ht
        have h₂ := h.mid _ ht
        rw [show 2*(n/2)=n by omega] at h₂
        exact hh h₂
      have h₂ : n/2 ∉ F := fun hm => hf.2 _ hm hp
      simp [midProb,D,Moment.diag,h₁,hp,h₂]
    simp [midProb,D,Moment.diag,h₁]
  obtain ⟨v,hv,hw⟩ := h.toFits.mask n
  rw [refund,he.1,he.2,sub_zero,mul_one]
  refine ⟨v,⟨hv.1.weaken (fun X hX => ⟨hX.1,hX.2,by norm_num⟩),hv.2⟩,?_⟩
  unfold slack
  split_ifs with hc
  · exact hw.le.trans (h.toFits.loss hc)
  rw [← v.const 1]
  exact hv.1.mono fun X _ => by unfold vacant; split <;> norm_num

end Erdos749.Moment.Shield
