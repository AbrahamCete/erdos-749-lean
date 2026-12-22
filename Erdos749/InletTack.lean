import Erdos749.InletRudder

/-! A fixed target tests only one of three high bins. Inside any
specified bin we can test low residues without multiplicities. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

variable {r s : ZMod P}

def options (P K t : ℕ) := Icc (t/P-3*K) (t/P)

def request (K : ℕ) (a : ZMod P × ZMod P) (t x i : ℕ) : ZMod K :=
  ↑(t/P)+↑i-(↑x+↑(head K a t)+1)

lemma in_options (hy : y < P*K) (h : raw K a x r+y=t) : x ∈ options P K t := by
  have hh : y/P < K := (Nat.div_lt_iff_lt_mul (pos P)).mpr (by rwa [mul_comm])
  have hy' : 0 ≤ y/P := Nat.zero_le _
  have ht := bin_lt K (move a r)
  apply mem_Icc.mpr
  rw [← h,Nat.add_div (pos P),raw_high]
  split <;> omega

omit [NeZero K] in
lemma scan (h : raw K a x r+y=t) :
    ∃ i < 3, hash K a y = request K a t x i := by
  have he : r+(y : ZMod P)=t := by rw [← h,Nat.cast_add,raw_low]
  obtain ⟨i,hi,j,_,hh⟩ := head_sum K a he
  let δ := if P ≤ raw K a x r % P + y % P then 1 else 0
  have hd : δ ≤ 1 := by unfold δ; split <;> decide
  have ht : t/P = x+K+bin K (move a r)+y/P+δ := by
    conv_lhs => rw [← h,Nat.add_div (pos P),raw_high]
  refine ⟨i+1-δ,by omega,?_⟩
  have h₁ : t/P+(i+1-δ)+bin K (move a y)=x+K+head K a t+j*K+y/P+1 := by omega
  have h₂ := congrArg (Nat.cast (R:=ZMod K)) h₁
  push_cast at h₂
  rw [ZMod.natCast_self] at h₂
  unfold request hash
  linear_combination -h₂

def trayLow (Y : Finset ℕ) (a : ZMod P × ZMod P) (i : ZMod K) :=
  (tray Y a i).image fun t : ℕ => (t : ZMod P)

omit [NeZero K] in
lemma raw_unique (h : raw K a x r+y=t) (h' : raw K a x s+z=t)
    (he : (y : ZMod P)=z) : y=z := by
  have h₁ : r+(y:ZMod P)=t := by rw [← h,Nat.cast_add,raw_low]
  have h₂ : s+(z:ZMod P)=t := by rw [← h',Nat.cast_add,raw_low]
  rw [he,← h₂] at h₁
  rw [add_right_cancel h₁] at h
  omega

end Erdos749.Inlet
