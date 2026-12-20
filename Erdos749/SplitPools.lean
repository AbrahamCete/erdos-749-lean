import Erdos749.SplitWords

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-! First place the auxiliary labels on a sphere. The second spherical
restriction acts on joint vertices, not on all pairs of prime lists. -/

variable {k : ℕ}

lemma sphere {V : Type} (S : Finset V) (f : V → ℕ) {m : ℕ}
    (hm : 5*k ≤ m) (hs : 2^m ≤ S.card) :
    ∃ T ⊆ S, 2^(m-5*k) ≤ T.card ∧
      ∀ u ∈ T, ∀ v ∈ T, Shear.radius k (f u) = Shear.radius k (f v) := by
  let g := fun u => Shear.radius k (f u)
  have he : ∀ u ∈ S, g u ∈ range (2^(5*k)) :=
    fun u _ => mem_range.mpr (Shear.radius_lt _ _)
  have hx : (range (2^(5*k))).card * 2^(m-5*k) ≤ S.card := by
    rwa [card_range,← pow_add,Nat.add_sub_of_le hm]
  obtain ⟨z,_,hz⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to he
    (nonempty_range_iff.mpr (by positivity)) hx
  exact ⟨_,filter_subset _ _,hz,fun _ hu _ hv =>
    (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩

lemma auxiliary_pool (hk : start ≤ k) :
    ∃ S ⊆ aux.pool k, 2^(bits r k-7*k) ≤ S.card ∧
      ∀ u ∈ S, ∀ v ∈ S, Shear.radius k (subword k u) = Shear.radius k (subword k v) := by
  have := (aux.large hk).1
  have he := sphere (aux.pool k) (subword k) (k := k)
    (m := bits r k-2*k) (by omega) (aux.good hk).many
  rwa [show bits r k-2*k-5*k = bits r k-7*k by omega] at he

def inner : Plan ℕ where
  pool k := if hk : start ≤ k then (auxiliary_pool hk).choose else ∅
  word := subword
  mass := bits r
  width := clock second
  live := Active second r

lemma inner_spec (hk : start ≤ k) :
    inner.pool k ⊆ aux.pool k ∧ 2^(bits r k-7*k) ≤ (inner.pool k).card ∧
      ∀ u ∈ inner.pool k, ∀ v ∈ inner.pool k,
        Shear.radius k (subword k u) = Shear.radius k (subword k v) := by
  simp only [inner,dite_eq_left hk]
  exact (auxiliary_pool hk).choose_spec

lemma joint_pool (hk : start ≤ k) :
    ∃ S ⊆ primary.pool k ×ˢ inner.pool k, 2^(budget k-14*k) ≤ S.card ∧
      ∀ u ∈ S, ∀ v ∈ S, Shear.radius k (joint k u) = Shear.radius k (joint k v) := by
  have := (aux.large hk).1
  have := (primary.large hk).1
  have hs : 2^(budget k-9*k) ≤ (primary.pool k ×ˢ inner.pool k).card := by
    rw [card_product]
    refine le_trans ?_ (Nat.mul_le_mul (primary.good hk).many (inner_spec hk).2.1)
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    unfold budget
    omega
  have he := sphere _ (joint k) (k := k) (m := budget k-9*k)
    (by unfold budget; omega) hs
  rwa [show budget k-9*k-5*k = budget k-14*k by omega] at he

def outer : Plan Pair where
  pool k := if hk : start ≤ k then (joint_pool hk).choose else ∅
  word := joint
  mass := budget
  width k := k^2
  live := Active first e

lemma outer_spec (hk : start ≤ k) :
    outer.pool k ⊆ primary.pool k ×ˢ inner.pool k ∧
    2^(budget k-14*k) ≤ (outer.pool k).card ∧
    ∀ u ∈ outer.pool k, ∀ v ∈ outer.pool k,
      Shear.radius k (joint k u) = Shear.radius k (joint k v) := by
  simp only [outer,dite_eq_left hk]
  exact (joint_pool hk).choose_spec

lemma outer_mem (hk : start ≤ k) {u : Pair} (hu : u ∈ outer.pool k) :
    u ∈ primary.pool k ×ˢ aux.pool k := by
  have hh := mem_product.mp ((outer_spec hk).1 hu)
  exact mem_product.mpr ⟨hh.1,(inner_spec hk).1 hh.2⟩

end Erdos749.Split
