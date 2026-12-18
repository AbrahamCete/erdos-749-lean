import Erdos749.DyadicPrices

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic

open Erdos749.Affine
variable {F S : Finset ℕ} {V : Finset Profile} {u k D R n : ℕ} {ρ : ℝ}

/-!
If u ≥ 2^(2D), height 2^u and valuation rank M allow at most
(2D)^(2u/D)·2^(M/D) distinct positive integers.
-/

theorem optimized (hd : 0 < D) (S : Finset ℕ) (u : ℕ) :
    (codes S D u).card^D ≤ (2*D)^(D*2^D+u) * 2^S.card := by
  obtain ⟨ρ,h,hr,he⟩ := discount hd
  have hh := pow_le_pow_left₀ (by positivity) (code_budget h hr hd S u) D
  rw [mul_pow,← pow_mul ρ,mul_comm u D,pow_mul ρ,he,inv_pow,← div_eq_mul_inv,
    div_le_iff₀ (by positivity),mul_pow,← pow_mul (Affine.price ρ 1),
    mul_comm (2^D) D,← pow_mul (Affine.price ρ D),mul_comm S.card D,
    pow_mul (Affine.price ρ D)] at hh
  have hh' : ((codes S D u).card:ℝ)^D ≤ (2*D:ℝ)^(D*2^D+u) * 2^S.card := by
    refine hh.trans ?_
    have hl := price_ge_one h hr (by decide : 0 < 1)
    have hu := price_ge_one h hr hd
    rw [pow_add,mul_right_comm _ ((2*D:ℝ)^u)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by linarith) (low_price h hr hd he) _)
        (pow_le_pow_left₀ (pow_nonneg (by linarith) _) (high_price hd he) _)
        (by positivity) (by positivity)) (by positivity)
  exact_mod_cast hh'

lemma summary_bound (hd : 0 < D) (he : 2*D = 2^k) (hu : 2^(2*D) ≤ u)
    (S : Finset ℕ) : (codes S D u).card^D ≤ 2^(2*k*u+S.card) := by
  have hh : D*2^D ≤ u := by
    rw [two_mul,pow_add] at hu
    exact (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans hu
  refine (optimized hd S u).trans ?_
  rw [he,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma integer_codes (hF : ∀ a ∈ F, a ≤ 2^u)
    (hv : ∀ a ∈ F, vp a ∈ hull V) (D : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ V.card ∧ (F.erase 0).card ≤ (codes S D u).card := by
  obtain ⟨S,hs,hsep⟩ := separates V
  have he (a) (ha : a ∈ F.erase 0) := code_exists S D
    (Nat.pos_of_ne_zero (mem_erase.mp ha).1) (hF a (mem_of_mem_erase ha))
  choose! f hf hh using he
  refine ⟨S,hs,card_le_card_of_injOn f (fun a ha => hf a ha) ?_⟩
  intro a ha b hb he
  have hm := hsep _ (hv a (mem_of_mem_erase ha)) _ (hv b (mem_of_mem_erase hb))
    (fun p hp => by
      have hh' : a.factorization p = b.factorization p := by
        rw [← hh a ha ⟨p,hp⟩,← hh b hb ⟨p,hp⟩,he]
      simp only [vp,hh'])
  refine Nat.eq_of_factorization_eq (mem_erase.mp ha).1 (mem_erase.mp hb).1 ?_
  intro p
  simpa [vp] using congrFun hm p

theorem rank_height (hF : ∀ a ∈ F, a ≤ 2^u) (hv : ∀ a ∈ F, vp a ∈ hull V)
    (hk : 1 ≤ k) (hu : 2^(2^k) ≤ u) :
    (F.erase 0).card^(2^(k-1)) ≤ 2^(2*k*u+V.card) := by
  let D := 2^(k-1)
  have he : 2*D = 2^k := by unfold D; rw [← pow_succ',Nat.sub_add_cancel hk]
  obtain ⟨S,hs,hh⟩ := integer_codes hF hv D
  exact (Nat.pow_le_pow_left hh D).trans
    ((summary_bound (by unfold D; positivity) he (by rwa [he]) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hs _)))

end Erdos749.Dyadic
