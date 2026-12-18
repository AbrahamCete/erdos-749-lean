import Erdos749.MixedStage

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Two-sided worst-case bound. In the lower bound the response may depend
on the entire history. In the upper bound the history need not satisfy
even the density condition if it obeys the corresponding size estimate.
-/

variable {P p s k A B L N H C K u : ℕ} {D F S : Finset ℕ}

def ready (K k : ℕ) :=
  8 ≤ K ∧ 4*K ≤ k ∧ allowance K ≤ k ∧ (2*allowance K)^2*(2*K)^4 ≤ k

lemma volume_pos (hr : ready K k) : 0 < volume K := by
  have : 0 < K := by have := hr.1; omega
  unfold volume
  positivity

lemma allowance_bound (hr : ready K k) :
    144*k + 2*(4*(1024*k)*volume K) + 64*(1024*k)*volume K ≤ allowance K*k := by
  have hh : k ≤ volume K*k := Nat.le_mul_of_pos_left _ (volume_pos hr)
  unfold allowance
  linarith only [hh]

theorem hard_stage (h : calibrated P u k) (hr : ready K k) :
    ∃ D, stage (P^2) K (allowance K*k) D ∧ D.card ≤ (2*volume K+1)*P ∧
      ∀ L > 0, L ≤ 4*u^2 →
        hard D ((L*P)^2) ((L*P)/k^10) ((k*u)^(2*k)) k := by
  obtain ⟨U,hu,hc,hw,hh⟩ := lower h
  have hk := h.hk
  have hK := hr.1
  have hk₀ : 0 < k := by omega
  have hp : P ≤ (k*u)^(68*k) := h.hi.trans
    (Nat.pow_le_pow_right (Nat.mul_pos hk₀ h.hu) (by omega))
  have hu' : U.card*u ≤ P := by
    have hl := Nat.mul_le_mul_right (U.card*u) (by nlinarith : 4 ≤ k^2)
    linarith only [hl,hc]
  have ht : U.card^2*u^2 ≤ 2*allowance K*k*P^2 := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left hu' _).trans (Nat.le_mul_of_pos_left _ (by
      have := volume_pos hr
      unfold allowance
      positivity))
  obtain ⟨S,hs,_,hs₀,hd,hs',hm⟩ := upper (hr.2.1.trans h.big) (by omega) hk h.hu hp hr.2.2.2 ht
  have he : stage (P^2) K (64*(1024*k)*volume K) S := ⟨hs,hd,hs'⟩
  have hc' : (U ∪ S).card ≤ (2*volume K+1)*P := by
    refine (card_union_le _ _).trans ?_
    have := (Nat.le_mul_of_pos_right U.card h.hu).trans hu'
    linarith only [this,hs₀]
  exact ⟨U ∪ S,(he.enlarge hu hw hm).relax (allowance_bound hr),hc',fun L hL hv =>
    (hh L hL hv).weaken subset_union_left le_rfl le_rfl le_rfl⟩

lemma enlarged_scale (hp : P ≤ (k*u)^(64*k)) (hk : 256 ≤ k) (hu : 0 < u)
    (hL : L ≤ 4*u^2) : L*P ≤ (k*u)^(68*k) := by
  have hk₀ : 0 < k := by omega
  have hku : 4 ≤ k^2 := by nlinarith
  calc
    _ ≤ (k^2*u^2)*(k*u)^(64*k) :=
      Nat.mul_le_mul (hL.trans (Nat.mul_le_mul_right _ hku)) hp
    _ = (k*u)^(2+64*k) := by rw [pow_add,mul_pow k u 2]
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)

/-- Size-only upper bound at a prescribed larger scale. -/
theorem placed_response (hr : ready K k) (hk : 256 ≤ k) (hu : 0 < u)
    (hp : 4*K ≤ P) (hp' : P ≤ (k*u)^(64*k)) (hv : u^2 ≤ L) (hw : L ≤ 4*u^2)
    (hd : D.card^2 ≤ 2*allowance K*k*P^2) :
    ∃ F, stage ((L*P)^2) K (64*(1024*k)*volume K) F ∧
      (∀ a ∈ F, 2*(L*P)^2 ≤ volume K*a) ∧
      ∀ n, ways D F n ≤ 4096*volume K*k := by
  have hK := hr.1
  have hL : u ≤ L := (Nat.le_self_pow (by decide) u).trans hv
  have h₁ := hp.trans (Nat.le_mul_of_pos_left P (hu.trans_le hL))
  have h₂ := enlarged_scale hp' hk hu hw
  have h₃ : D.card^2*u^2 ≤ 2*allowance K*k*(L*P)^2 := by
    rw [mul_pow L P]
    exact (Nat.mul_le_mul hd (Nat.pow_le_pow_left hL 2)).trans_eq (by ring)
  obtain ⟨F,hF,ha,_,ht,hs,hm⟩ := upper h₁ (by omega) hk hu h₂ hr.2.2.2 h₃
  have he : stage ((L*P)^2) K (64*(1024*k)*volume K) F := ⟨hF,ht,hs⟩
  exact ⟨F,he,ha,fun n => (hm n).trans_eq (by ring)⟩

theorem response (hr : ready K k) (hk : 256 ≤ k) (hu : 0 < u)
    (hp : 4*K ≤ P) (hp' : P ≤ (k*u)^(64*k)) (hv : u^2 ≤ L) (hw : L ≤ 4*u^2)
    (hd : D.card^2 ≤ 2*allowance K*k*P^2) :
    ∃ F, stage ((L*P)^2) K (allowance K*k) F ∧
      ∀ n, ways D F n ≤ 4096*volume K*k := by
  obtain ⟨F,he,_,hm⟩ := placed_response hr hk hu hp hp' hv hw hd
  exact ⟨F,he.relax (by have := allowance_bound hr; omega),hm⟩

def game (P L K C H : ℕ) :=
  ∀ D, stage (P^2) K C D → ∃ F, stage ((L*P)^2) K C F ∧ ∀ n, ways D F n ≤ H

lemma stage.response_size (hf : stage (P^2) K C F) (hr : ready K k) (hk : 256 ≤ k) :
    P/k^10 ≤ F.card := by
  have h₁ := hf.card_large hr.1
  have h₂ : 2 ≤ k^10 := (by omega : 2 ≤ k).trans (Nat.le_self_pow (by decide) k)
  have h₃ := (Nat.mul_le_mul_left _ h₂).trans (Nat.mul_div_le P (k^10) |>.trans'
    (le_of_eq (mul_comm _ _)))
  omega

/-- At every calibrated pair of scales, even among near-full stages,
the minimax mixed cap is between k and 4096·(2K)²·k. -/
theorem minimax (h : calibrated P u k) (hr : ready K k)
    (hv : u^2 ≤ L) (hw : L ≤ 4*u^2) :
    (∀ H, game P L K (allowance K*k) H → k ≤ H) ∧
      game P L K (allowance K*k) (4096*volume K*k) := by
  refine ⟨?_,fun _ hd => response hr h.hk h.hu (hr.2.1.trans h.big) h.hi hv hw hd.card_cost⟩
  intro H hh
  obtain ⟨D,hd,_,ht⟩ := hard_stage h hr
  obtain ⟨F,hf,hm⟩ := hh _ hd
  have hk := h.hk
  have hu := h.hu
  have hk₀ : 0 < k := by omega
  have hc : allowance K*k ≤ (k*u)^(2*k) := by
    calc
      _ ≤ k^2 := (Nat.mul_le_mul_right _ hr.2.2.1).trans_eq (sq k).symm
      _ ≤ (k*u)^2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hu) _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)
  obtain ⟨n,hn⟩ := ht L (lt_of_lt_of_le (by positivity) hv) hw _ hf.1
    (hf.response_size hr hk) (fun n => (hf.2.2 n).trans hc)
  exact hn.trans (hm n)

end Erdos749.Mixed
