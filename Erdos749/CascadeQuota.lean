import Erdos749.CascadeTransfer

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

def bill {p : ℕ} (s : State) (R : Row p) (X : Book) (k l : ℕ) :=
  ∑ x ∈ pairs X k l, mass R X s.g (power s.w k l) k l x

namespace Level
variable (d : Level) {p k l D loss toll cap : ℕ} {R : Row p} {s : State} {X : Book}

lemma bill_right [Fact p.Prime] (h : Stock s R X d.r d.b loss toll cap) (hp : 2*d.A < p)
    (hkl : Mixed s k l) (τ : Deal) :
    bill s R (d.batch X τ) k l ≤ ∑ x ∈ d.links k l, d.base s R X k l τ x := by
  apply le_trans (sum_le_sum (fun _ hx => d.base_term h hp hkl hx))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  exact product_subset_product (d.batch_sub _ _ _) (d.batch_sub _ _ _)

lemma combine (hg : s.g ≤ k) (hl : l ≤ k) :
    (d.links k l).card * ((s.g+1) * ((d.deck s.N).card * 2^(d.r*(k+l)+toll*k))) * 2^(2*k) ≤
      2^(d.R*(k+l)+(toll+5)*k)*(d.deck s.N).card*2^(d.b*(k+l)) := by
  have hc : (d.links k l).card ≤ 2^((d.c.e+d.b+1)*(k+l)) := by
    rw [links,card_product,mul_add,pow_add]
    exact Nat.mul_le_mul (d.pool_card k) (d.pool_card l)
  have he : s.g+1 ≤ 2^k := (Nat.succ_le_succ hg).trans Nat.lt_two_pow_self
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (Nat.mul_le_mul_right _ he)))
  calc
    _ = 2^((d.c.e+d.b+1)*(k+l) + k + (d.r*(k+l)+toll*k) + 2*k) * (d.deck s.N).card := by
      conv_rhs => rw [pow_add,pow_add,pow_add _ _ k]
      ring
    _ ≤ 2^(d.R*(k+l)+(toll+5)*k + d.b*(k+l))*(d.deck s.N).card := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      unfold R
      nlinarith
    _ = _ := by rw [pow_add]; ring

def Within (s : State) (R : Row p) (X : Book) (toll k l : ℕ) (τ : Deal) :=
  d.c.Active k l → bill s R (d.batch X τ) k l ≤ 2^(d.R*(k+l)+(toll+5)*k)

variable [Fact p.Prime]

lemma net (h : Stock s R X d.r d.b loss toll cap) (hp : 2*d.A < p)
    (hkl : Mixed s k l) (hg : s.g ≤ k) (ht : d.c.Active k l → d.Pay D toll s k l)
    (hu : d.Uniform D k l R) :
    Risk (d.deck s.N) (2^(2*k)) (d.Within s R X toll k l) := by
  by_cases ha : d.c.Active k l
  · apply Risk.markov (T := 2^(d.R*(k+l)+(toll+5)*k))
      (f := fun τ => bill s R (d.batch X τ) k l) (by positivity) _ (fun _ _ h _ => h)
    apply le_of_mul_le_mul_right _ (show 0 < 2^(d.b*(k+l)) by positivity)
    apply le_trans _ (d.combine hg hkl.2.1.le)
    rw [mul_right_comm]
    apply Nat.mul_le_mul_right
    apply le_trans (Nat.mul_le_mul_right _ (sum_le_sum (fun τ _ => d.bill_right h hp hkl τ)))
    rw [sum_comm,Finset.sum_mul]
    conv_rhs => rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum (d.base_sum h hkl (ht ha) hu ha)
  · exact Risk.sure fun _ _ h => (ha h).elim

lemma draw (h : Stock s R X d.r d.b loss toll cap) (hp : 2*d.A < p)
    (hg : s.g ≤ s.L) (hl : 1 ≤ s.L)
    (ht : ∀ k l, Mixed s k l → d.c.Active k l → d.Pay D toll s k l)
    (hu : Excellent s D d R) :
    ∃ τ ∈ d.deck s.N, ∀ k l, Mixed s k l → d.Within s R X toll k l τ := by
  have he (k) (hk : k ≥ s.L) (hn : k ≤ s.N) (l) (hl : l ∈ Ico s.L k) :
      Risk (d.deck s.N) (2^(2*k)) (d.Within s R X toll k l) := by
    have hh : Mixed s k l := ⟨(mem_Ico.mp hl).1,(mem_Ico.mp hl).2,hn⟩
    exact d.net h hp hh (hg.trans hk) (ht _ _ hh) (hu _ _ hh)
  obtain ⟨τ,hτ,hh⟩ := lottery (d.deck_nonempty _) hl he
  exact ⟨τ,hτ,fun k l h => hh k h.left.1 h.left.2 l (mem_Ico.mpr ⟨h.1,h.2.1⟩)⟩

end Level

end Erdos749.Cascade
