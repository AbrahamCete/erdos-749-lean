import Erdos749.EnvelopeThreshold

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Envelope

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair} {f φ : ℕ → ℕ}

/-! The mixed budget has to grow linearly in the short-pair exponent,
even for a cap-four host and a target of only cube-root growth. -/

lemma cheap (hs : 2 ≤ s) (hp : s ≤ p+1) :
    Partner.economy (host (fun _ => s)) p (4+(s+1)*s^2) := by
  intro N P h
  by_cases hn : 2 ≤ N
  · have hb := (card_le_card (contains monotone_const h)).trans
      (ledger_size (fun _ => s) hn)
    refine hb.trans ?_
    have hl := Nat.pow_le_pow_right (by omega : 0 < N) (hs.trans hp)
    have hu := Nat.pow_le_pow_right (by omega : 0 < N) hp
    rw [add_mul 4,mul_pow,show 2^2 = (4:ℕ) by decide]
    rw [mul_right_comm (s+1) (N^s)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ hu)
  · have hh : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨_,_,_,ha,hb⟩ := h _ hv
      omega
    simp [hh]

lemma weak (hc : compatible (host (fun _ => 4*(k+2))) B (k+1)) :
    ¬ Partner.strong B 1 := by
  rintro ⟨C,hC⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  have he : Tendsto (fun i : ℕ => 2^(i*8) : ℕ → ℕ) atTop atTop := by
    simp_rw [mul_comm _ 8,pow_mul]
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨i,hi,h₁,h₂⟩ := ((ht.eventually_gt_atTop C).and
    ((he.eventually hC).and (polynomial 8 (k*3)))).exists
  have hw := windows (s := 2*i) (a := 4) (f := fun _ => 4*(k+2))
    monotone_const (by omega) (by omega) hc 0
  rw [window_zero,show 2*i*4 = i*8 by omega] at hw
  change (2^(i*8))^1 ≤ C*(box B (2^(i*8))).card^(2*1+1) at h₁
  rw [pow_one] at h₁
  have h₃ := Nat.pow_le_pow_left hw 3
  rw [mul_pow,← pow_mul,← pow_mul] at h₃
  have h₄ := h₃.trans (Nat.mul_le_mul_left _ h₂)
  rw [← pow_add] at h₄
  have h₅ := h₁.trans (Nat.mul_le_mul_left C h₄)
  have hn := Nat.mul_lt_mul_of_pos_right hi (by positivity : 0 < 2^(2*i*3+i))
  rw [← pow_add,show i+(2*i*3+i) = i*8 by omega] at hn
  exact hn.not_ge h₅

def guarantee (p k : ℕ) :=
  ∀ D, (∀ n, sumRep D n ≤ 4) → (∃ d, Partner.economy D p d) →
    ∃ B, Disjoint D B ∧ (∀ n, sumRep B n ≤ 2) ∧ compatible D B k ∧ Partner.strong B 1

theorem linear_budget (p : ℕ) :
    guarantee p (6*p+3) ∧ ∀ k, 4*(k+2) ≤ p+1 → ¬guarantee p (k+1) := by
  constructor
  · rintro D hc ⟨d,hd⟩
    convert Partner.polynomial (by decide : 0 < 1) hc hd using 1
    ext B
    rw [show (2*1+(4*1+2)*p+1) = 6*p+3 by omega]
  · intro k hp h
    obtain ⟨B,_,_,hm,he⟩ := h _ (host_cap _) ⟨_,cheap (by omega) hp⟩
    exact weak hm he

end Erdos749.Trap.Envelope
