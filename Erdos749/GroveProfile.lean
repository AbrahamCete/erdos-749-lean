import Erdos749.GroveSlow

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Cost at precision 1/k. Control *all* sums of the prefix, so that
adding the next mark costs at most two and the profile has no large jumps. -/

def Chart (k C N : ℕ) :=
  ∃ F ⊆ range N, (∀ t, ways F F t ≤ C) ∧ ∀ v ≤ N, k*(holes F v).card ≤ v

lemma chart_exists (k N : ℕ) : ∃ C, Chart k C N := by
  refine ⟨N,range N,Subset.rfl,fun t => (FiniteTest.ways_card_left ..).trans_eq
    (card_range _),?_⟩
  intro v hv
  have he : holes (range N) v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hl,hh⟩ := mem_sdiff.mp hx
    have := mem_range.mp hl
    exact hh (mem_support.mpr ⟨x,mem_range.mpr (by omega),0,
      mem_range.mpr (by omega),add_zero _⟩)
  simp [he]

def cost (k N : ℕ) := Nat.find (chart_exists k N)

lemma cheapest (k N : ℕ) : Chart k (cost k N) N := Nat.find_spec (chart_exists k N)

lemma cost_le : cost k N ≤ C ↔ Chart k C N := by
  constructor
  · intro h
    obtain ⟨F,hF,hc,hd⟩ := cheapest k N
    exact ⟨F,hF,fun t => (hc t).trans h,hd⟩
  · exact Nat.find_min' (chart_exists k N)

lemma Chart.test (h : Chart k C N) : FiniteTest.test k C N := by
  obtain ⟨F,hF,hc,hd⟩ := h
  exact ⟨F,mem_powerset.mpr hF,fun t ht => ⟨hc t,hd _ (mem_range.mp ht)⟩⟩

lemma cost_test (h : FiniteTest.test k C (2*N)) : cost k N ≤ C :=
  cost_le.mpr (crop h)

lemma cost_mono (k : ℕ) : Monotone (cost k) := by
  intro n N hn
  obtain ⟨F,_,hc,hd⟩ := cheapest k N
  refine cost_le.mpr ⟨F ∩ range n,inter_subset_right,fun t =>
    (ways_mono inter_subset_left inter_subset_left _).trans (hc t),?_⟩
  intro v hv
  refine le_trans (Nat.mul_le_mul_left k (card_le_card ?_)) (hd _ (hv.trans hn))
  intro t ht
  obtain ⟨hl,hh⟩ := mem_sdiff.mp ht
  refine mem_sdiff.mpr ⟨hl,fun hm => hh ?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_support.mp hm
  have := mem_range.mp hl
  exact mem_support.mpr ⟨x,mem_inter.mpr ⟨hx,mem_range.mpr (by omega)⟩,
    y,mem_inter.mpr ⟨hy,mem_range.mpr (by omega)⟩,rfl⟩

lemma Chart.step (h : Chart k C N) (hk : 2 ≤ k) : Chart k (C+2) (N+1) := by
  obtain ⟨F,hF,hc,hd⟩ := h
  let S := {N} ∪ F
  have he : F ⊆ S := subset_union_right
  have hz : 0 ∈ S := by
    by_cases hn : N = 0
    · simp [S,hn]
    by_contra hx
    have ha : 1 ≤ (holes F 1).card := card_pos.mpr ⟨0,mem_sdiff.mpr
      ⟨mem_range.mpr (by decide),fun hh => by
        obtain ⟨x,hl,y,_,hy⟩ := mem_support.mp hh
        obtain rfl : x = 0 := by omega
        exact hx (he hl)⟩⟩
    have := (Nat.mul_le_mul_left k ha).trans (hd 1 (by omega))
    omega
  have hn : N ∈ support S := mem_support.mpr ⟨N,mem_union_left _
    (mem_singleton_self _),0,hz,add_zero _⟩
  refine ⟨S,union_subset (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
    (hF.trans (range_mono (by omega))),?_,?_⟩
  · intro t
    have hs (T : Finset ℕ) : ways {N} T t ≤ 1 :=
      (FiniteTest.ways_card_left ..).trans_eq (card_singleton _)
    apply (ways_union_left {N} F S t).trans
    apply (Nat.add_le_add (hs S) (ways_union F {N} F t)).trans
    rw [ways_comm F {N}]
    have := hs F
    have := hc t
    omega
  intro v hv
  refine le_trans (Nat.mul_le_mul_left k (card_le_card ?_))
    ((hd (min v N) (min_le_right ..)).trans (min_le_left ..))
  intro t ht
  obtain ⟨hl,hh⟩ := mem_sdiff.mp ht
  have := mem_range.mp hl
  have : t ≠ N := fun h => hh (h.symm ▸ hn)
  exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun hm => hh (support_mono he hm)⟩

theorem cost_step (hk : 2 ≤ k) (N : ℕ) : cost k (N+1) ≤ cost k N + 2 :=
  cost_le.mpr ((cheapest k N).step hk)

theorem cost_iff : erdos_749 ↔ ∀ k ≥ 2, ∃ C, ∀ N, cost k N ≤ C := by
  rw [FiniteTest.finite_iff]
  constructor
  · intro h k hk
    obtain ⟨C,hC⟩ := h k (by omega)
    exact ⟨C,fun N => cost_test (hC _)⟩
  intro h k _
  obtain ⟨C,hC⟩ := h (k+2) (by omega)
  refine ⟨C,fun N => Chart.test ?_⟩
  obtain ⟨F,hF,hc,hd⟩ := cost_le.mp (hC N)
  exact ⟨F,hF,hc,fun v hv => (Nat.mul_le_mul_right _ (by omega : k ≤ k+2)).trans (hd v hv)⟩

theorem divergent_iff : ¬ erdos_749 ↔ ∃ k ≥ 2, Tendsto (cost k) atTop atTop := by
  rw [cost_iff]
  push Not
  constructor
  · rintro ⟨k,hk,h⟩
    refine ⟨k,hk,(cost_mono k).tendsto_atTop_atTop fun C => ?_⟩
    obtain ⟨N,hN⟩ := h C
    exact ⟨N,hN.le⟩
  rintro ⟨k,hk,h⟩
  exact ⟨k,hk,fun C => (h.eventually (eventually_gt_atTop C)).exists⟩

end Erdos749.Grove
