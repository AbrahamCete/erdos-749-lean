import Erdos749.GroveDurable

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Optimize the replay length at each scale, with no asymptotic
assumption on the finite test. The optimum here is over finite sets. -/

variable {f G : ℕ → ℕ} {S : Calendar} {F : Finset ℕ}

def Exact (g u : ℕ) := ∃ F ⊆ range u, (∀ t, ways F F t ≤ g) ∧ ∀ t < u, t ∈ support F

lemma cheap (hu : u ≤ K) : Exact K u := by
  refine ⟨range u,Subset.rfl,fun t => ?_,fun t ht =>
    mem_support.mpr ⟨t,mem_range.mpr ht,0,mem_range.mpr (by omega),rfl⟩⟩
  exact (FiniteTest.ways_card_left ..).trans ((card_range u).le.trans hu)

lemma finite_exact (h : FiniteTest.test (u+1) K (2*u)) : Exact K u := by
  obtain ⟨F,hF,hg,he⟩ := crop h
  refine ⟨F,hF,hg,fun t ht => ?_⟩
  by_contra hn
  have hh : 1 ≤ (holes F u).card := card_pos.mpr
    ⟨t,mem_sdiff.mpr ⟨mem_range.mpr ht,hn⟩⟩
  exact Nat.not_succ_le_self _ ((Nat.le_mul_of_pos_right _ hh).trans (he u le_rfl))

def space (f : ℕ → ℕ) (a : ℕ) := 2^(width f a)/2-2

def quota (f : ℕ → ℕ) (a : ℕ) := 2^f (band a)

def best (f : ℕ → ℕ) (a : ℕ) :=
  Nat.findGreatest (Exact (quota f a)) (space f a)

lemma best_exact (f : ℕ → ℕ) (a : ℕ) : Exact (quota f a) (best f a) :=
  Nat.findGreatest_spec (Nat.zero_le _) (cheap (Nat.zero_le _))

lemma best_ge (h : u ≤ space f a) (he : Exact (quota f a) u) : u ≤ best f a :=
  Nat.le_findGreatest h he

def openSet (f : ℕ → ℕ) := {a ∈ centers f | 1 ≤ f (band a) ∧ 6 ≤ mesh f a}

lemma best_fits (ha : a ∈ openSet f) : a ∈ places f (best f) := by
  have hh := ha.2.2
  have hx : 4 ≤ 2^width f a := by
    have := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold width room; omega : 2 ≤ width f a))
    omega
  have hs : best f a ≤ space f a := Nat.findGreatest_le _
  unfold space at hs
  refine ⟨ha.1,?_⟩
  change 2*(best f a+2) ≤ 2^width f a
  omega

end Erdos749.Grove
