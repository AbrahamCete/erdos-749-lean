import Erdos749.PulseRebase

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

/-! The maximum by itself wastes the high-row saving. Keep a
simultaneous bound on the number of roots with any competitor. -/

namespace Kit
variable (a : Kit) {p k l N : ℕ}

def Thin (R : Row p) (k l : ℕ) :=
  ∀ x ∈ a.pool k l, (fibre R k l (a.pool k l) x).card ≤ 2^(3*k)
def Rare (R : Row p) (k l : ℕ) :=
  (repeaters R k l (a.pool k l)).card * 2^(5*k+(3*k)*(a.g+1)) ≤ 2^(a.rate*k+a.price k l*a.g)
def Ready (R : Row p) (k l : ℕ) := a.Thin R k l ∧ a.Rare R k l

lemma bounded (hp : 2^a.D ≤ p) (k l) : Bounded p k l (a.pool k l) := by
  intro x hx
  obtain ⟨hu,hv⟩ := mem_product.mp (a.sub _ _ hx)
  exact ⟨(a.code.small univ k _ hu).mono hp,(a.code.small univ l _ hv).mono hp⟩

lemma pool_count (hl : a.start ≤ l) (ht : l < k) :
    (a.pool k l).card ≤ 2^(a.rate*k+a.bill k l) := by
  rw [pool,card_product,a.supply (hl.trans ht.le),pow_add]
  exact Nat.mul_le_mul_left _ (a.lower_count hl k)

lemma mates (ht : l < k) (x) (hx : x ∈ a.pool k l) :
    ((a.pool k l).filter (Aligned l x)).card ≤ 2^(a.e*(k-l)) :=
  (card_le_card (filter_subset_filter _ (a.sub k l))).trans
    (a.code.word_count ht (a.sub _ _ hx))

variable [Fact p.Prime]

lemma thin_risk (hp : 2^a.D ≤ p) (hN : k ≤ N) (hk : deadline p a.D ≤ k)
    (hl : a.start ≤ l) (ht : l < k) :
    Risk (space p N) (2^(4*k)) (fun w => a.Thin (extend w) k l) := by
  have hc : (a.pool k l).card ≤ 2^(a.D*(2*k)) := by
    apply (a.pool_count hl ht).trans
    apply Nat.pow_le_pow_right (by decide)
    have h₁ := (a.size_le k l).trans (Nat.mul_le_mul_left _ ht.le)
    have h₂ : a.rate*k ≤ a.e*k := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    unfold D
    linarith
  have hm : ∀ x ∈ a.pool k l,
      ((a.pool k l).filter (Aligned l x)).card ≤ 2^(0+4)*p^(k-l) := by
    intro x hx
    apply (a.mates ht x hx).trans
    rw [pow_mul]
    have he := (Nat.pow_le_pow_right (by decide) (by unfold D; omega : a.e ≤ a.D)).trans hp
    exact (Nat.pow_le_pow_left he _).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hh := maximum hN (a.bounded hp k l) hk hc hm
  rw [zero_add] at hh
  exact hh

lemma rare_risk (hp : 2^a.D ≤ p) (hN : k ≤ N) (hl : a.start ≤ l) (ht : l < k) :
    Risk (space p N) (2^(3*k)) (fun w => a.Rare (extend w) k l) := by
  let f := fun w : Draw p N => (repeaters (extend w) k l (a.pool k l)).card
  apply Risk.markov (T := 2^(a.rate*k+a.price k l*a.g))
    (f := fun w => f w * 2^(5*k+(3*k)*(a.g+1))) (by positivity) _ (fun _ _ h => h)
  have he := repeat_total hN (a.bounded hp k l) (a.mates ht)
  apply le_of_mul_le_mul_right _ (pow_pos (Fact.out (p := p.Prime)).pos (k-l))
  rw [← Finset.sum_mul]
  calc
    _ = ((∑ w ∈ space p N, f w) * p^(k-l))*2^(8*k+(3*k)*(a.g+1)) := by
      rw [show 8*k+(3*k)*(a.g+1) = 5*k+(3*k)*(a.g+1)+3*k by omega,pow_add _ _ (3*k)]
      ring
    _ ≤ ((a.pool k l).card*2^(a.e*(k-l))*(space p N).card)*2^(8*k+(3*k)*(a.g+1)) :=
      Nat.mul_le_mul_right _ he
    _ ≤ (2^(a.rate*k+a.bill k l)*2^(a.e*(k-l))*(space p N).card)*2^(8*k+(3*k)*(a.g+1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (a.pool_count hl ht)))
    _ = 2^(a.rate*k+a.bill k l+a.e*(k-l)+(8*k+(3*k)*(a.g+1)))*(space p N).card := by
      rw [pow_add _ (_+a.e*(k-l)),pow_add _ (_+a.bill k l)]; ring
    _ ≤ 2^(a.rate*k+a.price k l*a.g+a.D*(k-l))*(space p N).card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := a.balance hl ht; unfold bill D e; omega))
    _ = 2^(a.rate*k+a.price k l*a.g)*(space p N).card*(2^a.D)^(k-l) := by
      rw [pow_add,pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)

theorem rows (hp : 2^a.D ≤ p) (N : ℕ) :
    ∃ R : Row p, ∀ k ≥ a.L p, k ≤ N → ∀ l ∈ Ico (a.L p) k, a.Ready R k l := by
  let F := fun k l (w : Draw p N) => a.Ready (extend w) k l
  have hh : ∀ k ≥ a.L p, k ≤ N → ∀ l ∈ Ico (a.L p) k,
      Risk (space p N) (2^(2*k)) (F k l) := by
    intro k hk hk' l hl
    obtain ⟨hl,ht⟩ := mem_Ico.mp hl
    unfold L at hk hl
    have hu : 2*2^(2*k) ≤ 2^(3*k) := by
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Risk.and ((a.thin_risk hp hk' (by omega) (by omega) ht).shrink
      (hu.trans (Nat.pow_le_pow_right (by decide) (by omega))))
      ((a.rare_risk hp hk' (by omega) ht).shrink hu)
  have h₀ : 1 ≤ a.L p := by unfold L deadline; omega
  obtain ⟨w,_,hw⟩ := lottery (F := F) (show (space p N).Nonempty from univ_nonempty) h₀ hh
  exact ⟨extend w,hw⟩

end Kit

end Erdos749.Pulse
