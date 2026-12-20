import Erdos749.JettyFill
import Erdos749.JettyPin

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

def indices (n a b : ℕ) :=
  (range n).filter fun l => (lane n).b < l ∧ a < n-l ∧ n-l ≤ b

lemma index_mem : l ∈ indices n a b ↔ Near l n ∧ a < n-l ∧ n-l ≤ b := by
  simp only [indices,Near,mem_filter,mem_range]
  tauto

def pool (F : Fleet K) (n a b t : ℕ) :=
  (indices n a b).biUnion fun l => partners (F l) n t

lemma pool_congr {G : Fleet K} (h : ∀ i < n, F i = G i) (a b t : ℕ) :
    pool F n a b t = pool G n a b t :=
  biUnion_congr rfl fun _ hi => by rw [h _ (index_mem.mp hi).1.2]

lemma index_size (hl : Near l n) : n-l ≤ (lane n).width := by
  have := hl.1
  unfold Lane.width
  omega

lemma sum_binary (S : Finset ℕ) (g : ℕ → ℕ) (h : ∀ i ∈ S, g i < m)
    (hi : Set.InjOn g S) : ∑ i ∈ S, 2^g i ≤ (2:ℕ)^m := by
  rw [← sum_image (f := fun x => 2^x) hi]
  apply le_trans (b := ∑ i ∈ range m, 2^i)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact mem_range.mpr (h _ hi)
    exact fun _ _ _ => Nat.zero_le _
  clear h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    omega

lemma index_geometric (n a b : ℕ) :
    ∑ i ∈ indices n a b, 2^((lane n).width-(n-i)) ≤ 2^((lane n).width-a) := by
  apply sum_binary
  · intro l hl
    obtain ⟨hh,ht,_⟩ := index_mem.mp hl
    have := index_size hh
    omega
  · intro i hi j hj he
    have ht := (index_mem.mp hi).1
    have hr := (index_mem.mp hj).1
    have := index_size ht
    have := index_size hr
    have := ht.2
    have := hr.2
    dsimp only at he
    omega

lemma pool_size (hn : Mature n) (hF : earlier L F n) (a b t : ℕ) :
    (pool F n a b t).card ≤ 272*L*purse n^3 * 2^((lane n).width-a) := by
  apply (card_biUnion_le ..).trans
  apply le_trans _ (Nat.mul_le_mul_left _ (index_geometric n a b))
  rw [mul_sum]
  exact sum_le_sum fun l hl => partner_cost hn (index_mem.mp hl).1
    (hF _ (index_mem.mp hl).1.2) _

end Erdos749.Jetty
