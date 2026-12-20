import Erdos749.ShardOutput

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Shard

variable (a : Pulse.Kit) {k : ℕ}

abbrev first := a.L (fieldSize a) + 4*(a.e+1)+32

lemma large (h : first a ≤ k) : a.start ≤ k := by
  unfold first Pulse.Kit.L at h
  omega

lemma circle_lt {u : Word} (h : first a ≤ k) (hu : u ∈ a.full k) :
    (lens a).circle k u < 2^k := by
  have hv := (lens a).half (raw a hu)
  have hk : 4*(a.e+1)+32 ≤ k := by unfold first at h; omega
  have hh : 2*k ≤ 2^(k/2) := by
    have hg : k/2-3 < 2^(k/2-3) := Nat.lt_two_pow_self
    rw [show k/2 = k/2-3+3 by omega, pow_add]
    omega
  calc
    _ ≤ ∑ _i ∈ range (2*k), (2^(a.e+1))^2 :=
      sum_le_sum fun i hi => Nat.pow_le_pow_left (hv.1 i (mem_range.mp hi)).le _
    _ ≤ 2^(k/2) * (2^(a.e+1))^2 := by
      rw [sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hh
    _ < _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

lemma spherical {S : Finset Word} {t : ℕ} (h : first a ≤ k) (hs : S ⊆ a.full k)
    (ht : 2^((t+1)*k) ≤ S.card) :
    ∃ Z ⊆ S, 2^(t*k) ≤ Z.card ∧
      ∀ u ∈ Z, ∀ v ∈ Z, (lens a).circle k u = (lens a).circle k v := by
  have hm : (range (2^k)).card * 2^(t*k) ≤ S.card := by
    rw [card_range,← pow_add,add_comm]
    simpa only [add_mul,one_mul] using ht
  have hh : ∀ u ∈ S, (lens a).circle k u ∈ range (2^k) :=
    fun u hu => mem_range.mpr (circle_lt a h (hs hu))
  have hr : (range (2^k)).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  obtain ⟨v,_,hv⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hh hr hm
  exact ⟨_,filter_subset _ _,hv,fun _ ha _ hb =>
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm⟩

end Erdos749.Shard
