import Erdos749.MixedOrder

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Uniform theorem, all integer old side lengths P large enough and every
positive integer enlargement L. The large-gap case uses the unavoidable
one mixed sum; the unbounded regime uses the hostile random history.
-/

open Filter

variable {P k K u L H : ℕ}

def cutoff (K : ℕ) :=
  256 + 4*K + allowance K + (2*allowance K)^2*(2*K)^4

lemma cutoff_ready (hK : 8 ≤ K) (hk : cutoff K ≤ k) :
    256 ≤ k ∧ ready K k := by
  unfold cutoff at hk
  exact ⟨by omega,hK,by omega,by omega,by omega⟩

lemma choose_scale (hK : 8 ≤ K) (hu : 0 < u)
    (hp : 4*(cutoff K)^(20*cutoff K) ≤ P) :
    ∃ k, 256 ≤ k ∧ ready K k ∧ 4*k^(20*k) ≤ P ∧ P ≤ (k*u)^(64*k) ∧
      (calibrated P u k ∨ k = cutoff K) := by
  let a := cutoff K
  obtain ⟨ha,hr⟩ := cutoff_ready hK (le_refl a)
  by_cases hh : 4*(a*u)^(20*a) ≤ P
  · obtain ⟨k,hk,h⟩ := calibrate ha hu hh
    exact ⟨k,h.hk,(cutoff_ready hK hk).2,(Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hu) _)).trans h.lo,h.hi,.inl h⟩
  · refine ⟨a,ha,hr,hp,?_,.inr rfl⟩
    have := Nat.le_mul_of_pos_right a hu
    calc
      _ ≤ 4*(a*u)^(20*a) := le_of_not_ge hh
      _ ≤ a*u*(a*u)^(20*a) := Nat.mul_le_mul_right _ (by omega)
      _ = (a*u)^(20*a+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

lemma game.one (hh : game P L K (allowance K*k) H)
    (hr : ready K k) (hk : 256 ≤ k) (hu : 0 < u) (hp : 4*K ≤ P)
    (hp' : P ≤ (k*u)^(64*k)) (hL : 0 < L) : 1 ≤ H := by
  have hK := hr.1
  have hk₀ : 0 < k := by omega
  have hp₀ : 0 < P := by omega
  have hv := hp'.trans (Nat.pow_le_pow_right (Nat.mul_pos hk₀ hu) (by omega : 64*k ≤ 68*k))
  obtain ⟨D,hd,_,_,ht,hs,_⟩ := upper (D := ∅) hp (by omega) hk hu hv hr.2.2.2 (by simp)
  have he : stage (P^2) K (64*(1024*k)*volume K) D := ⟨hd,ht,hs⟩
  obtain ⟨F,hf,hm⟩ := hh _ (he.relax (by have := allowance_bound hr; omega))
  obtain ⟨a,ha⟩ := card_pos.mp (by have := he.card_large hK; omega : 0 < D.card)
  obtain ⟨b,hb⟩ := card_pos.mp (by
    have := hf.card_large hK
    have : 0 < L*P := by positivity
    omega : 0 < F.card)
  exact (card_pos.mpr ⟨(a,b),mem_solutions.mpr ⟨⟨ha,hb⟩,rfl⟩⟩).trans_le (hm (a+b))

/-- Uniform sharp order. For fixed K, the least worst-case mixed
cap H is comparable to log(LP)/log(L log P), simultaneously in P,L.
Both stages have hole fraction ≤ 23/K². The same upper bound works
against *any* history of the indicated size, regardless of span. -/
theorem sharp_order (hK : 8 ≤ K) :
    ∀ᶠ P in atTop, ∀ L > 0, ∃ k : ℕ,
      (k:ℝ) ≤ cutoff K * orderScale P L ∧ orderScale P L ≤ 68*k ∧
      (∀ H, game P L K (allowance K*k) H → k ≤ cutoff K*H) ∧
      (∀ D : Finset ℕ, D.card^2 ≤ 2*allowance K*k*P^2 →
        ∃ F, stage ((L*P)^2) K (allowance K*k) F ∧
          ∀ n, ways D F n ≤ 4096*volume K*k) ∧
      game P L K (allowance K*k) (4096*volume K*k) := by
  apply eventually_atTop.mpr
  refine ⟨4*cutoff K^(20*cutoff K),?_⟩
  intro P hp L hL
  let u := Nat.sqrt L
  have hu : 0 < u := Nat.sqrt_pos.mpr hL
  have hv : u^2 ≤ L := Nat.sqrt_le' L
  have hw : L ≤ 4*u^2 := by
    have := Nat.lt_succ_sqrt' L
    change L < (u+1)^2 at this
    nlinarith
  obtain ⟨k,hk,hr,h₀,h₁,h₂⟩ := choose_scale hK hu hp
  have ha := (cutoff_ready hK (le_refl _)).1
  have hc : 0 < cutoff K := by omega
  have hkP : 4*K ≤ P := by
    have := hr.2.1
    have := Nat.le_self_pow (show 20*k ≠ 0 by omega) k
    omega
  have hh := log_ratio_bounds hk hu h₀ h₁ hv hw
  have hupp := fun {D : Finset ℕ} => response (D := D) hr hk hu hkP h₁ hv hw
  refine ⟨k,?_,hh.2,?_,fun _ => hupp,fun _ hd => hupp hd.card_cost⟩
  · rcases h₂ with he | rfl
    · have h₃ := (he.order hv hw).1
      have h₄ : (1:ℝ) ≤ cutoff K := by exact_mod_cast hc
      nlinarith [hh.1]
    · exact le_mul_of_one_le_right (by positivity) hh.1
  · intro H hgame
    rcases h₂ with he | rfl
    · exact ((minimax he hr hv hw).1 H hgame).trans (Nat.le_mul_of_pos_left H hc)
    · exact Nat.le_mul_of_pos_right _ (hgame.one hr hk hu hkP h₁ hL)

end Erdos749.Mixed
