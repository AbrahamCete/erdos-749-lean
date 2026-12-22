import Erdos749.GroveRecall

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Long completely covered intervals recur in every terminal power
window, jointly with an all-prefix growth estimate on the same set. -/

variable {A : Set ℕ}

def Returns (A : Set ℕ) (r u : ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∃ a ≤ n, n*2^r ≤ a*2^r + 2*n ∧ Run A a u

lemma Run.full (h : Run A a u) (hu : 61 ≤ u) : Full A a := by
  intro t ht
  obtain ⟨hl,hh⟩ := mem_Ico.mp ht
  apply h
  rw [pow_add,mul_comm (4^a)] at hl
  rw [add_assoc,pow_add,mul_comm (4^a)] at hh
  exact mem_Ico.mpr ⟨by omega,hh.trans_le (Nat.mul_le_mul_right _ (by omega))⟩

lemma Run.shorten (h : Run A a u) (hv : v ≤ u) : Run A a v := by
  intro t ht
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  exact h _ (mem_Ico.mpr ⟨hl,hu.trans_le (Nat.mul_le_mul_right _ (by omega))⟩)

lemma Returns.size (h : Returns A r u) (hu : 61 ≤ u) :
    ∀ᶠ N in atTop, N^(2^r-3) ≤ (box A N).card^(2*2^r) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (2*2^r)))
  filter_upwards [eventually_ge_atTop (4^(m+3))] with N hN
  let n := Nat.log 4 N - 3
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 4) hN
  have he : n+3 = Nat.log 4 N := Nat.sub_add_cancel ((Nat.le_add_left ..).trans hh)
  obtain ⟨⟨a,ha,hl,hr⟩,hp⟩ := hm n (by omega)
  apply grow ha hl (hr.full hu) hp
  · rw [he]; exact Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) hN))
  · rw [show n+4 = Nat.log 4 N + 1 by rw [← he]]
    exact Nat.lt_pow_succ_log_self (by decide) _

lemma returned (h : ∀ a ∈ hosts r u, Run A a u) (hr : 1 ≤ r) :
    Returns A r u := by
  filter_upwards [tendsto_atTop.mp (log_grows (by decide : 1 < 2)) (r+1+4*(u+2))] with n hn
  obtain ⟨a,ha,hl,hu⟩ := hosts_prev hr hn
  exact ⟨a,by omega,margin (by unfold band; omega : r ≤ band n) hu,h a ha⟩

theorem durable :
    ∃ (B : ℕ) (K : ℝ), 0 < K ∧ ∀ᶠ u : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∃ A : Set ℕ,
        (∀ t, sumRep A t ≤ B*(⌈K*refined (log (↑(2*u : ℕ)))⌉₊+2^r)) ∧
        Returns A r u ∧ (u:ℝ)/(u+3) ≤ (A+A).upperDensity ∧
        ∀ᶠ N in atTop, N^(2^r-3) ≤ (box A N).card^(2*2^r) := by
  obtain ⟨B,_,hB⟩ := recall
  obtain ⟨K,hK,hs⟩ := Keel.table
  obtain ⟨m,hm⟩ := eventually_atTop.mp hs
  refine ⟨B,K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (m+61)] with u hu
  intro r hr
  obtain ⟨A,hc,hp,_,hd⟩ := hB (Nat.succ_pos u) hr (hm (2*u) (by omega) (u+1))
  have hh := returned (fun a ha => (hp a ha).2 (Nat.lt_succ_self _)) hr
  exact ⟨A,hc,hh,hd (Nat.lt_succ_self _),hh.size (by omega)⟩

end Erdos749.Grove
