import Erdos749.MixedFresh

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Sharp mixed cost with an exactly frozen history. The lower bound is
witnessed by a single stage against all possible extensions, including
those chosen after seeing it, and actually holds even without freezing.
-/

open Filter

variable {P k K u L H C : ℕ} {D G : Finset ℕ}

lemma tolerance (hr : ready K k) (hk : 256 ≤ k) (hu : 0 < u) :
    allowance K*k ≤ (k*u)^(2*k) := by
  have hk₀ : 0 < k := by omega
  calc
    _ ≤ k^2 := (Nat.mul_le_mul_right _ hr.2.2.1).trans_eq (sq k).symm
    _ ≤ (k*u)^2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hu) _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)

lemma forced.relax (hf : forced D P L K C k) (hc : H ≤ C) :
    forced D P L K H k := fun G hG => hf G (hG.relax hc)

lemma one_fresh (hr : ready K k) (hk : 256 ≤ k) (hu : 0 < u) (hp : 4*K ≤ P)
    (hp' : P ≤ (k*u)^(64*k)) (hg : gap K ≤ L) :
    ∃ D, stage (P^2) K (allowance K*k) D ∧ forced D P L K C 1 := by
  have hK := hr.1
  have hk₀ : 0 < k := by omega
  have hp₀ : 0 < P := by omega
  have hv := hp'.trans (Nat.pow_le_pow_right (Nat.mul_pos hk₀ hu) (by omega : 64*k ≤ 68*k))
  obtain ⟨D,hd,_,hc,ht,hs,_⟩ := upper (D := ∅) hp (by omega) hk hu hv hr.2.2.2 (by simp)
  have he : stage (P^2) K (64*(1024*k)*volume K) D := ⟨hd,ht,hs⟩
  refine ⟨D,he.relax (by have := allowance_bound hr; omega),?_⟩
  intro G hG
  have hn : ¬ G ⊆ D := by
    intro hh
    have hu' := (card_le_card hh).trans hc
    have ht' := hG.card_large hK
    have h₁ := Nat.mul_le_mul_right P hg
    unfold gap at h₁
    linarith only [hu',ht',h₁,hp₀]
  obtain ⟨a,ha⟩ := card_pos.mp (by have := he.card_large hK; omega : 0 < D.card)
  obtain ⟨b,hb⟩ := sdiff_nonempty.mpr hn
  exact ⟨a+b,card_pos.mpr ⟨(a,b),mem_solutions.mpr ⟨⟨ha,hb⟩,rfl⟩⟩⟩

/-- Uniform frozen-prefix minimax: the optimal mixed cost has order
log(LP)/log(L log P), with constants depending on K alone. -/
theorem sharp_fresh (hK : 8 ≤ K) :
    ∀ᶠ P : ℕ in atTop, ∀ L, gap K ≤ L → ∃ k : ℕ,
      (k:ℝ) ≤ cutoff K * orderScale P L ∧ orderScale P L ≤ 68*k ∧
      (∀ D, stage (P^2) K (allowance K*k) D →
        continuation D P L K (allowance K*k) (4096*volume K*k)) ∧
      (∃ D, stage (P^2) K (allowance K*k) D ∧
        ∀ G, stage ((L*P)^2) K (allowance K*k) G →
          ∃ n, k ≤ cutoff K * ways D (G \ D) n) := by
  apply eventually_atTop.mpr
  refine ⟨4*cutoff K^(20*cutoff K),?_⟩
  intro P hp L hg
  have hL : 0 < L := by unfold gap at hg; omega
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
  refine ⟨k,?_,hh.2,fun D => extend hr hk hu hkP h₁ hv hw (gap_big hg),?_⟩
  · rcases h₂ with he | rfl
    · have h₃ := (he.order hv hw).1
      have h₄ : (1:ℝ) ≤ cutoff K := by exact_mod_cast hc
      nlinarith [hh.1]
    · exact le_mul_of_one_le_right (by positivity) hh.1
  · rcases h₂ with he | rfl
    · obtain ⟨D,hd,_,hf⟩ := hostile_prefix he hr
      refine ⟨D,hd,?_⟩
      intro G hG
      obtain ⟨n,hn⟩ := (hf L hg hw).relax (tolerance hr hk hu) _ hG
      exact ⟨n,hn.trans (Nat.le_mul_of_pos_left _ hc)⟩
    · obtain ⟨D,hd,hf⟩ := one_fresh (C := allowance K*cutoff K) hr hk hu hkP h₁ hg
      refine ⟨D,hd,?_⟩
      intro G hG
      obtain ⟨n,hn⟩ := hf _ hG
      exact ⟨n,Nat.le_mul_of_pos_right _ hn⟩

end Erdos749.Mixed
