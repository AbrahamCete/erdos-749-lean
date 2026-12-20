import Erdos749.CascadeRate

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! Write g = n + 4 so all rate comparisons are polynomial inequalities
on the nonnegative orthant. The unit is 1024 bits. -/

variable (n : ℕ)

def clock (e surplus : ℕ) (he : 4 ≤ e) (hd : 0 < surplus) : Clock :=
  ⟨2*e+surplus,e,by omega,he⟩

def inner := clock (122880*(n+4)) 32768 (by omega) (by decide)
def middle := clock (122880*(n+4)*(n+3)) (1024*(30*n+103)) (by nlinarith) (by omega)
def outer := clock (122880*(n+4)^2) (1024*(70*n+262)) (by ring_nf; omega) (by omega)

def second : Level := ⟨middle n,(inner n).h,(inner n).e⟩
def first : Level := ⟨outer n,(second n).H,(second n).R⟩
def width := (first n).H

def large := 245760*(n+4)
def small := 122880*(n+4)
def price (k l : ℕ) := (if (outer n).Active k l then large n else small n)*l+1000*k

def frame (L N : ℕ) : State := ⟨L,N,n+4,price n⟩

lemma width_eq : width n + 3068 = 491520*(n+4)^2+102400*(n+4) := by
  simp only [width,first,second,Level.H,outer,middle,inner,clock]
  ring

lemma rate_eq : (first n).R = 245760*(n+4)^2 := by
  simp only [first,second,Level.R,outer,middle,inner,clock]
  ring

lemma second_eq : (second n).R = 122880*(n+4)^2 := by
  simp only [second,Level.R,middle,inner,clock]
  ring

lemma bounds : 6 ≤ (outer n).e ∧ 6 ≤ (middle n).e ∧ 5 ≤ (inner n).e ∧
    (second n).H ≤ width n ∧ (inner n).h ≤ width n := by
  simp only [width,first,second,Level.H,outer,middle,inner,clock]
  ring_nf
  omega

lemma bottom_rates {k l} (hl : 1 ≤ l) (hk : l < k) (ha : (inner n).Active k l) :
    (inner n).BottomRate (width n) k l := by
  apply Clock.affordable _ hl hk (bounds n).2.2.1 _ ha
  all_goals
    simp only [width,first,second,Level.H,outer,middle,inner,clock]
    ring_nf
    omega

lemma outer_rates : (first n).Rates (width n) (large n) (outer n) := by
  constructor <;>
    simp only [large,width,first,second,Level.H,Level.R,outer,middle,inner,clock] <;>
    ring_nf <;> omega

lemma upper_rates : (second n).Rates (width n) (large n) (outer n) := by
  constructor <;>
    simp only [large,width,first,second,Level.H,Level.R,outer,middle,inner,clock] <;>
    ring_nf <;> omega

lemma lower_rates : (second n).Rates (width n) (small n) (middle n) := by
  constructor <;>
    simp only [small,width,first,second,Level.H,Level.R,outer,middle,inner,clock] <;>
    ring_nf <;> omega

variable {L N k l : ℕ}

lemma first_balance (ha : (first n).c.Active k l) :
    Balance (frame n L N) (first n).R 6 24 k l := by
  change (outer n).Active k l at ha
  rw [Balance,rate_eq]
  simp only [frame,price,ha,↓reduceIte,large]
  ring_nf
  omega

lemma second_balance : Balance (frame n L N) (second n).R 3 0 k l := by
  rw [Balance,second_eq]
  simp only [frame,price,small,large]
  split <;> ring_nf <;> omega

lemma first_pay (hL : 1 ≤ L) (hk : Mixed (frame n L N) k l)
    (ha : (first n).c.Active k l) : (first n).Pay (width n) 24 (frame n L N) k l := by
  change (outer n).Active k l at ha
  exact Level.pay _ _ (hL.trans hk.1) hk.2.1 le_rfl ha
    (by simp [frame,price,ha]) (outer_rates n)

lemma second_pay (hL : 1 ≤ L) (hk : Mixed (frame n L N) k l)
    (ha : (second n).c.Active k l) : (second n).Pay (width n) 0 (frame n L N) k l := by
  by_cases hh : (outer n).Active k l
  · exact Level.pay _ _ (hL.trans hk.1) hk.2.1 (by decide) hh
      (by simp [frame,price,hh]) (upper_rates n)
  · exact Level.pay _ _ (hL.trans hk.1) hk.2.1 (by decide) ha
      (by simp [frame,price,hh]) (lower_rates n)

end Erdos749.Cascade
