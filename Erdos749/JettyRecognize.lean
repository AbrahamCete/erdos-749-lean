import Erdos749.JettyEligible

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

def scales (n : ℕ) (w : Word (lane n).width) :=
  (range 17).biUnion fun i => window
    ((((lane n).high w).val + 4^(n-(lane n).b)*i)*4^(lane n).b)

lemma scales_size (n : ℕ) (w : Word (lane n).width) : (scales n w).card ≤ 68 := by
  apply (card_biUnion_le ..).trans
  apply le_trans (b := ∑ _i ∈ range 17, 4)
  · exact sum_le_sum (fun _ _ => window_card _)
  simp

lemma scale_window (h : 4^l ≤ y) (hu : y < 17*4^l) (hb : b ≤ l) :
    l ∈ window (y/4^b * 4^b) := by
  let t := y/4^b*4^b
  have he : 4^l ≤ t := calc
    _ = 4^l/4^b*4^b := (Nat.div_mul_cancel (pow_dvd_pow _ hb)).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_le_div_right h)
  have ht : t < 4^(l+3) := by
    have hh : t ≤ y := Nat.div_mul_le_self ..
    rw [pow_add]
    omega
  have hp := lt_of_lt_of_le (by positivity : 0 < 4^l) he
  have hl := Nat.log_lt_of_lt_pow hp.ne' ht
  exact mem_Icc.mpr ⟨by change Nat.log 4 t - 3 ≤ l; omega,Nat.le_log_of_pow_le (by decide) he⟩

lemma scales_mem (h : Near l n) (hy : y ∈ shell (R.store (fabric l))) :
    l ∈ scales n ((lane n).front y) := by
  let b := (lane n).b
  let q := y/4^b
  let i := q/4^(n-b)
  have he : i < 17 := by
    unfold i q
    rw [Nat.div_div_eq_div_mul, ← pow_add,Nat.add_sub_of_le (lane n).right]
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    exact (mem_shell.mp hy).1.2.trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) h.2.le))
  refine mem_biUnion.mpr ⟨i,mem_range.mpr he,?_⟩
  rw [Lane.high_val,Splice.cut,ZMod.val_natCast]
  change l ∈ window ((q%4^(n-b) + 4^(n-b)*(q/4^(n-b)))*4^b)
  rw [Nat.mod_add_div]
  exact scale_window (mem_shell.mp hy).1.1 (mem_shell.mp hy).1.2 h.1.le

end Erdos749.Jetty
