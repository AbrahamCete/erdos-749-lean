import Erdos749.JettyFar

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

def sail (F : Fleet K) (P : Shell n k) (z : Word n) (t : Tags k × Word (lane n).width) :=
  (far F P z).filter fun y : ℕ =>
    z-y ∈ P.layer (fabric n) t.1 ∧ (lane n).front (z-y).val = t.2

lemma sail_count (hn : Mature n) (hF : earlier L F n)
    (t : Tags k × Word (lane n).width) :
    (sail F P z t).card ≤ 17 +
      Foresight.total (rate K) F n n (residue z t.2,z-P.φ t.1)*(68*purse n) := by
  apply far_bundle (u := t.1.1) hn hF
  · exact fun _ hh => old_bound hn (mem_filter.mp hh).1
  · exact fun y hh => low_exact z y (mem_filter.mp hh).2.2
  exact fun _ hh => agrees_of (raw_link (mem_filter.mp hh).2.1)

def Clear (F : Fleet K) (n : ℕ) (b : ℝ) :=
  ∀ t, (Foresight.total (rate K) F n n t : ℝ) ≤ 16*b*√(n:ℝ)

theorem far_count {B b : ℝ} (hb : 0 < b) (hn : Mature n)
    (hd : Scale (lane n) k B) (hP : Regular P (office n) L)
    (hF : earlier L F n) (h : Clear F n b) (z : Word n) :
    ((far F P z).card:ℝ) ≤ (36*L)*(17+16*b*√(n:ℝ)*(68*purse n)) := by
  have he : (far F P z).card ≤ ∑ t ∈ highOpts P z, (sail F P z t).card := by
    apply by_cover
    intro y hy
    obtain ⟨i,hi⟩ := (P.store_mem _).mp (mem_filter.mp hy).2
    exact ⟨(i,_),high_mem hn hy hi,mem_filter.mpr ⟨hy,hi,rfl⟩⟩
  apply (Nat.cast_le.mpr he).trans
  rw [Nat.cast_sum]
  let r := 17+16*b*√(n:ℝ)*(68*purse n)
  apply le_trans (b := ∑ _t ∈ highOpts P z, r)
  · apply sum_le_sum
    intro t _
    apply (Nat.cast_le.mpr (sail_count (z := z) hn hF t)).trans
    push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h _) (by positivity))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast high_size hd hP z)
    (by unfold r; positivity)

end Erdos749.Jetty
