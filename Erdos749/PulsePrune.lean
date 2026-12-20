import Erdos749.PulsePaint

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

namespace Plan
variable (a : Plan) {p k l J : ℕ} {R : Row p} {σ : a.Paint k}

def cuts (R : Row p) (J k : ℕ) (σ : a.Paint k) :=
  (Ico J k).biUnion fun l => (a.bad R k l σ).image Prod.fst

lemma paint (hk : 1 ≤ k) (h : ∀ l ∈ Ico J k, a.kit.Ready R k l) :
    ∃ σ, ∀ l ∈ Ico J k, a.Pass R k l σ := by
  have hr : Risk univ (2^k) (fun σ => ∀ l ∈ Ico J k, a.Pass R k l σ) := by
    apply Risk.all (F := a.Pass R k) (2^k) (by positivity)
    · rw [Nat.card_Ico]
      exact (Nat.sub_le _ _).trans (Nat.lt_two_pow_self (n := k)).le
    intro l hl
    rw [← pow_add,← two_mul]
    exact a.pass_risk (h l hl)
  by_contra! hn
  have he : failure univ (fun σ => ∀ l ∈ Ico J k, a.Pass R k l σ) = univ := by
    ext σ
    rw [mem_failure]
    obtain ⟨l,hl,hh⟩ := hn σ
    exact ⟨And.left,fun h => ⟨h,fun he => hh (he l hl)⟩⟩
  unfold Risk at hr
  rw [he] at hr
  have hpos : 0 < (univ : Finset (a.Paint k)).card :=
    card_pos.mpr ⟨(fun _ => ⟨0,mem_range.mpr (by positivity)⟩),mem_univ _⟩
  have ht := Nat.lt_two_pow_self (n := k)
  exact (lt_of_eq_of_lt (Nat.mul_one _).symm
    (Nat.mul_lt_mul_of_pos_left (by omega : 1 < 2^k) hpos)).not_ge hr

lemma retained (hk : a.start ≤ k) (h : ∀ l ∈ Ico J k, a.Pass R k l σ) :
    (a.shades k).card*2^(a.net*k) ≤ (a.full k \ a.cuts R J k σ).card := by
  have hd : (a.cuts R J k σ).card*2^(3*k) ≤ k*2^(a.rate*k) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [Finset.sum_mul]
    apply (sum_le_sum (s := Ico J k) (fun l hl =>
      (Nat.mul_le_mul_right _ card_image_le).trans (h l hl))).trans
    rw [sum_const,smul_eq_mul,Nat.card_Ico]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h₀ := a.pos_total.trans_le (a.start_le.trans hk)
  have he : 2*(a.cuts R J k σ).card ≤ 2^(a.rate*k) := by
    apply le_of_mul_le_mul_left _ h₀
    rw [← mul_assoc,mul_comm (k*2)]
    apply le_trans _ hd
    apply Nat.mul_le_mul_left
    have := Nat.lt_two_pow_self (n := k)
    rw [← show k+k+k = 3*k by omega,pow_add,pow_add]
    nlinarith
  have hb : 2*((a.shades k).card*2^(a.net*k)) ≤ 2^(a.rate*k) := by
    rw [shades,card_range,← pow_add,mul_comm,← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    have hh := Nat.mul_le_mul_right k a.slack
    unfold net rate e b
    rw [Nat.sub_mul,Nat.sub_mul]
    linarith only [hh,h₀,Nat.sub_add_cancel (by linarith :
      (3*a.d+16+4)*k ≤ a.B*a.g*k),Nat.sub_add_cancel (Nat.mul_le_mul_right k (le_trans
        (by omega : 3 ≤ 3*a.d+21) a.slack))]
  have hh := card_le_card_sdiff_add_card (s := a.full k) (t := a.cuts R J k σ)
  rw [a.supply hk] at hh
  omega

structure Chosen (R : Row p) (J k : ℕ) (S : Finset Word) : Prop where
  sub : S ⊆ a.full k
  many : 2^(a.net*k) ≤ S.card
  paint : ∃ (σ : a.Paint k) (j : ℕ), ∀ u ∈ S, a.colour k σ u = j ∧ u ∉ a.cuts R J k σ

lemma choose_words (hk : a.start ≤ k) (h : ∀ l ∈ Ico J k, a.kit.Ready R k l) :
    ∃ S, a.Chosen R J k S := by
  obtain ⟨σ,hs⟩ := a.paint (a.pos_total.trans_le (a.start_le.trans hk)) h
  have he : (a.shades k).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  obtain ⟨j,_,hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun u _ => a.in_shades σ u) he (a.retained hk hs)
  exact ⟨_,fun _ hu => (mem_sdiff.mp (mem_filter.mp hu).1).1,hj,σ,j,
    fun _ hu => ⟨(mem_filter.mp hu).2,(mem_sdiff.mp (mem_filter.mp hu).1).2⟩⟩

end Plan

end Erdos749.Pulse
