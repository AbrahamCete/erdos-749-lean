import Erdos749.CascadeTrim

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

namespace Level

variable (d : Level) {p k l f t cap : ℕ} {R : Row p} {s : State} {X : Book} {τ : Deal}

/-- Charge every later violation to this lower vertex when its
conditional profile is too heavy. The tail is geometric in k, not l. -/
lemma down_cost (hl : Period s l) (hf : f+5 ≤ 18)
    (hb : ∀ k l, Mixed s k l → d.Within s R X t k l τ) :
    (d.DownCut s R (d.batch X τ) t l).card ≤ 2^((d.R-(f+5))*l) := by
  let V := fun k => if d.c.Active k l then badLower s R (d.batch X τ) d.R t k l else ∅
  have hh (k) (hk : k ≥ l+1) (hn : k ≤ s.N) :
      ((V k).card*2^(18*l))*2^k ≤ 2^(d.R*l) := by
    have hm : Mixed s k l := ⟨hl.1,hk,hn⟩
    by_cases ha : d.c.Active k l
    · have h := lower_cost (hb k l hm ha)
      rw [mul_assoc,← pow_add]
      simp only [V,ha,↓reduceIte]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 18*l+k ≤ 19*k))).trans h
    · simp [V,ha]
  have hs := geometric (f := fun k => (V k).card*2^(18*l)) (by positivity)
    (Nat.succ_le_succ hl.2) hh
  rw [← Finset.sum_mul,pow_succ,← mul_assoc] at hs
  simp only [Nat.succ_eq_add_one] at hs
  have he : (∑ k ∈ Ico (l+1) (s.N+1), (V k).card)*2^(18*l) ≤ 2^(d.R*l) := by
    have := Nat.le_mul_of_pos_right
      ((∑ k ∈ Ico (l+1) (s.N+1), (V k).card)*2^(18*l)) (show 0 < 2^l by positivity)
    omega
  apply card_biUnion_le.trans
  apply le_of_mul_le_mul_right _ (show 0 < 2^(18*l) by positivity)
  apply he.trans
  rw [← pow_add,← add_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

lemma retained (h : Stock s R X d.r d.b f t cap) (hl : d.c.start ≤ s.L)
    (hf : f+5 ≤ 18) (hr : f ≤ d.r) (hc₀ : 6 ≤ d.c.e) (hk : Period s k) (hτ : τ ∈ d.deck s.N)
    (hw : ∀ k l, Mixed s k l → d.c.Active k l → Balance s d.R f t k l)
    (hb : ∀ k l, Mixed s k l → d.Within s R X t k l τ) :
    2^((d.R-(f+3))*k) ≤ (d.trim s R (d.batch X τ) t k).card := by
  have he : f+6 ≤ d.R := by
    unfold Level.R
    omega
  have hm := hl.trans hk.1
  have hk' : 1 ≤ k := by unfold Clock.start Tagged.Scheme.start at hm; omega
  have hu := d.up_cost he hk hw hb
  have hv := d.down_cost hk hf hb
  have H := (card_union_le _ _).trans (Nat.add_le_add hu hv)
  have hc : 2^((d.R-(f+2))*k) ≤ (d.batch X τ k).card := by
    rw [d.batch_size hτ hk.2 (h.small k hk),d.c.size hm,Clock.supply]
    apply le_trans _ (Nat.mul_le_mul_left _ (h.size k hk))
    rw [← pow_add,← add_mul,show d.R-(f+2) = d.c.e-2+(d.r-f) by
      unfold Level.R; have := d.c.many; omega]
  have hd : 2^((d.R-(f+3))*k)*2 ≤ 2^((d.R-(f+2))*k) := by
    rw [← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    rw [show d.R-(f+2) = d.R-(f+3)+1 by omega,add_mul,one_mul]; omega
  have ha : 2^((d.R-(f+5))*k)*2 ≤ 2^((d.R-(f+3))*k) := by
    rw [← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    rw [show d.R-(f+3) = d.R-(f+5)+2 by omega,add_mul]; omega
  have := card_le_card_sdiff_add_card (s := d.batch X τ k)
    (t := d.UpCut s R (d.batch X τ) k ∪ d.DownCut s R (d.batch X τ) t k)
  unfold trim
  omega

end Level

end Erdos749.Cascade
