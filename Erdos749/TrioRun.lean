import Erdos749.TrioPrune

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trio

namespace Plan
variable (a : Plan)

def state (N : ℕ) : State := ⟨a.first,N,a.g,fun _ _ => 0⟩

theorem finite_choice (N : ℕ) :
    ∃ X : Book, Stock (a.state N) (0 : Row (ambient (a.D+3))) X
      a.e (a.D+3) (a.width+5) 0 (2^a.m) := by
  have hj : a.kit.L (Shard.fieldSize a.kit) ≤ a.first := by unfold first Shard.first; omega
  obtain ⟨R,hr⟩ := Shard.rows a.kit a.fare a.funded hj N
  have hL : a.start ≤ a.first := Shard.large a.kit le_rfl
  obtain ⟨σ,hσ⟩ := a.painting hL hr
  choose! X hX using fun k (hk : a.first ≤ k) (hk' : k ≤ N) =>
    a.choose_words hk (hσ k hk hk')
  refine ⟨Shard.pages a.kit R X, Shard.publish a.kit R (fun k hk hk' => (hX _ hk hk').sub)
    (fun k hk hk' => (hX _ hk hk').many) hL ?_⟩
  intro k l hl ht hk x hx
  exact a.mixed hL (mem_Ico.mpr ⟨hl,ht⟩) (hX k (hl.trans ht.le) hk)
    (hX l hl (ht.le.trans hk)) hx

/-- Two independent high constraints per triple, and three lower tips.
The prime and the row alphabet stay fixed as the horizon grows. -/
theorem growth :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*a.g) ∧
      ∀ α : ℝ, α*((a.D+3+4:ℕ):ℝ) < a.net →
        ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  apply geometric_growth (L := a.first) (by omega) a.net_pos
  intro N
  obtain ⟨X,hX⟩ := a.finite_choice N
  refine ⟨seq (a.state N) (0 : Row (ambient (a.D+3))) X, cap hX a.orders,?_⟩
  intro k hk hk'
  simpa only [net,radixFor,← pow_mul] using prefix_size hX (k := k) ⟨hk,hk'⟩

end Plan

open Erdos749.Pulse (initWeight stagger)

variable {m B d g : ℕ}

lemma wrap (hm : 0 < m) (hp : (B+d)^(m-1) ≤ 2*B^(m-1)) :
    initWeight m B d (m-1) ≤ 2 * initWeight m B d 0 := by
  unfold initWeight
  simpa only [Nat.sub_add_cancel hm,Nat.sub_self,pow_zero,mul_one,one_mul] using hp

def scheme (hm : 0 < m) (hB : 0 < B) (hp : 2*B^m ≤ (B+d)^m)
    (hw : (B+d)^(m-1) ≤ 2*B^(m-1))
    (hg : 2 ≤ g) (ho : 2^m ≤ 2*g) (he : 16384 ≤ 4*B*g)
    (hs : 7*d+22 ≤ 4*B*g) : Plan :=
  ⟨⟨stagger hm hB d,B,d,Duet.stair,wrap hm hw,by
    intro i hi
    simpa only [zero_add,one_mul] using Pulse.meets hm hB hp _ hi⟩,g,hg,ho,he,hs⟩

end Erdos749.Trio
