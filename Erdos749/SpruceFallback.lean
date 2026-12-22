import Erdos749.JuniperRate

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Spruce
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Fall back to the previous smooth alphabet instead of the binary
alphabet. A large but fixed start-up cost is then harmless. -/

lemma increase {p : Rod} (hp : p.bounded L) (hl : L ≤ H) : p.bounded H := by
  induction p with
  | dot => trivial
  | node k hk p ih => exact ⟨hp.1.trans hl,ih hp.2⟩

lemma widen (h : Short L b n) (hl : L ≤ H) : Short H b n := by
  obtain ⟨U,hu⟩ := h
  exact ⟨U,hu.size,hu.many,fun _ hp => increase (hu.good _ hp) hl⟩

lemma fallback (h : Radix L t b m M) (hc : ∀ u ≤ 2^m, Short L c u)
    (hn : n ≤ 2^(t*k)) : Short L (c+b*k) n := by
  induction k generalizing n with
  | zero =>
    simp at hn
    simpa using hc n (hn.trans Nat.one_le_two_pow)
  | succ k ih =>
    by_cases hw : n ≤ 2^m
    · exact (hc n hw).pad (Nat.le_add_right ..)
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


lemma step (hr : 2*(j+16) ≤ r) : (r+1)^(j+4) ≤ r^(j+16) := by
  have hh : (r+1)^(j+4) ≤ 2*r^(j+4) := by
    simpa using Delta.discount (p:=r+1) (h:=1) (d:=j+4) (by omega) (by omega)
  apply (hh.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ r))).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

lemma annual (r : ℕ) : r^23 + (r+1)^22 ≤ (r+1)^23 := by
  rw [pow_succ' r 22,pow_succ' (r+1) 22,add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _

theorem repeated (hj : 17 ≤ j) :
    ∃ a : ℕ, ∀ᶠ r : ℕ in atTop, ∀ n ≤ 2^(r^(j+16)), Short (r^(j+16)) (a+r^23) n := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((radix hj).and (eventually_ge_atTop (2*(j+16))))
  let a := u^(j+16)+1
  refine ⟨a,eventually_atTop.mpr ⟨u,?_⟩⟩
  intro r hr
  induction r,hr using Nat.le_induction with
  | base =>
    have hp := (hu u le_rfl).2
    have hl : 2 ≤ u^(j+16) := (by omega : 2 ≤ u).trans (Nat.le_self_pow (by omega) _)
    intro n hn
    have hh : n < 2^a := hn.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    exact Short.pad (bits hl hh) (Nat.le_add_right ..)
  | succ r hr ih =>
    have hm := (hu _ hr).2
    obtain ⟨M,hM⟩ := (hu _ (Nat.le_succ_of_le hr)).1
    have hc (n) (hn : n ≤ 2^((r+1)^(j+4))) : Short ((r+1)^(j+16)) (a+r^23) n :=
      widen (ih n (hn.trans (Nat.pow_le_pow_right (by decide) (step hm))))
        (Nat.pow_le_pow_left (by omega) _)
    intro n hn
    have hh : (r+1)^(j+16) = (r+1)^(j-5)*(r+1)^21 := by
      rw [←pow_add,show j-5+21=j+16 by omega]
    rw [hh] at hn
    apply (fallback hM hc hn).pad
    rw [←pow_succ' (r+1) 21,add_assoc]
    exact Nat.add_le_add_left (annual r) _

theorem coding (hj : 17 ≤ j) :
    ∀ᶠ r : ℕ in atTop, Nonempty (Code (r^(j+16)) (r^(j+16)) (r^24)) := by
  obtain ⟨a,ha⟩ := repeated hj
  filter_upwards [ha,eventually_ge_atTop (a+2)] with r h hr
  have hl : 2 ≤ r^(j+16) := (by omega : 2 ≤ r).trans (Nat.le_self_pow (by omega) _)
  refine prepare hl (Nat.one_le_pow _ _ (by omega)) (fun n hn => (h n hn).pad ?_)
  rw [pow_succ r 23]
  have hw : r ≤ r^23 := Nat.le_self_pow (by decide) _
  have := Nat.mul_le_mul_left (r^23) (by omega : 2 ≤ r)
  omega

end Erdos749.Spruce
