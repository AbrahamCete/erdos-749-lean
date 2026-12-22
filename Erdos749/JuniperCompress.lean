import Erdos749.JuniperRadix

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Divide by the selected radix after subtracting one nonnegative
representative. Even if it exceeds the radix, it cannot overshoot. -/

theorem Radix.compress (h : Radix L t b m M) (hL : 2 ≤ L)
    (hn : n ≤ 2^(t*k)) : Short L (m+1+b*k) n := by
  induction k generalizing n with
  | zero =>
    simp at hn
    have hh := Nat.one_lt_pow (n:=m+1) (by omega) (by decide : 1 < 2)
    simpa [Short] using (bits hL (hn.trans_lt hh))
  | succ k ih =>
    by_cases hw : n ≤ 2^m
    · have hh := bits hL (hw.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
      exact Short.pad hh (Nat.le_add_right ..)
    obtain ⟨x,hx,hs,he⟩ := h.take n
    have hu : x ≤ n := hx.trans (le_of_not_ge hw)
    obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hu).mp he
    have hm : q ≤ 2^(t*k) := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^t)
      rw [mul_add,mul_one,add_comm,pow_add] at hn
      exact (Nat.mul_le_mul_right q h.gain).trans
        (hq.symm.le.trans ((Nat.sub_le ..).trans hn))
    have hj := ((ih hm).factor h.smooth).add hs
    rw [← hq,Nat.sub_add_cancel hu] at hj
    exact hj.pad (by rw [mul_add,mul_one];omega)

lemma prepare (hL : 2 ≤ L) (hb : 1 ≤ b) (h : ∀ n ≤ 2^k, Short L b n) :
    Nonempty (Code L k b) := by
  choose! f hf using fun n hn => (show ∃ U, Spells L b n U from h n hn)
  let g n := if n = 2^k then [Rod.binary k] else f n
  refine ⟨g,fun n hn => ?_,ite_eq_left rfl⟩
  unfold g
  split
  next he =>
    subst n
    exact ⟨by simp, hb, by simpa using Rod.binary_bound hL k⟩
  next => exact hf _ hn

def bill (r d : ℕ) := r^(2*d+22)
def depth (r d : ℕ) := r^(3*d+22)
def limit (r d : ℕ) := r^(d+22)

lemma depth_eq (r d : ℕ) : depth r d = r^d * bill r d := by
  rw [depth,bill,← pow_add]; ring_nf

lemma bill_eq (r d : ℕ) : bill r d = r^d * limit r d := by
  rw [limit,bill,← pow_add]; ring_nf

theorem coding (hd : 11 ≤ d) :
    ∀ᶠ r : ℕ in atTop, Nonempty (Code (limit r d) (depth r d) (2*bill r d)) := by
  filter_upwards [radix (j:=d+6) (by omega),eventually_ge_atTop 2] with r h hr
  obtain ⟨M,hm⟩ := h
  have he : Radix (limit r d) (r^(d+1)) r (r^(d+10)) M := by
    rwa [show d+6-5=d+1 by omega] at hm
  have hL : 2 ≤ limit r d := hr.trans (Nat.le_self_pow (by omega) _)
  have hp : 0 < bill r d := by unfold bill;positivity
  refine prepare hL (by omega) (fun n hn => ?_)
  have hu : depth r d = r^(d+1)*r^(2*d+21) := by
    unfold depth;rw [←pow_add];ring_nf
  rw [hu] at hn
  apply (he.compress hL hn).pad
  have ht : r^(d+10) < bill r d := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [show r*r^(2*d+21)=bill r d from (pow_succ' r (2*d+21)).symm]
  omega

end Erdos749.Juniper
