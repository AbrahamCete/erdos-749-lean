import Erdos749.InletBalance

/-! The two possible carries, from the prime cycle and from the bin
label, stay separate. The same identities will be used in both
directions, for cap and for coverage. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

variable {r s : ZMod P}

def head (K : ℕ) (a : ZMod P × ZMod P) (t : ℕ) :=
  bin K (a.1*(t:ZMod P)+a.2+a.2)

def raw (K : ℕ) (a : ZMod P × ZMod P) (x : ℕ) (r : ZMod P) :=
  r.val + P*(x+K+bin K (move a r))

def pins (K : ℕ) := (range 2 ×ˢ range 3).image fun t => t.1*K+t.2

lemma pins_card (K : ℕ) : #(pins K) ≤ 6 :=
  card_image_le.trans (by simp)

omit [NeZero K] in
lemma mem_pins (hi : i < 2) (hj : j < 3) : i*K+j ∈ pins K :=
  mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,rfl⟩

lemma val_sum (r s : ZMod P) :
    ∃ i < 2, r.val+s.val = (r+s).val+P*i := by
  refine ⟨(r.val+s.val)/P,(Nat.div_lt_iff_lt_mul (pos P)).mpr ?_,?_⟩
  · have := r.val_lt
    have := s.val_lt
    omega
  · rw [ZMod.val_add,Nat.mod_add_div]

lemma bin_sum (K : ℕ) (r s : ZMod P) :
    ∃ i < 2, ∃ j < 2, bin K r + bin K s + i = bin K (r+s) + j*K := by
  obtain ⟨j,hj,h⟩ := val_sum r s
  refine ⟨if P ≤ (K*r.val)%P+(K*s.val)%P then 1 else 0,by split <;> decide,j,hj,?_⟩
  unfold bin
  rw [← Nat.add_div (pos P),← mul_add,h,mul_add,show K*(P*j)=P*(j*K) by ring,
    Nat.add_mul_div_left _ _ (pos P)]

lemma head_sum (K : ℕ) (a : ZMod P × ZMod P) (h : r+s=(t : ZMod P)) :
    ∃ i < 2, ∃ j < 2, bin K (move a r) + bin K (move a s) + i = head K a t + j*K := by
  have hh : move a r + move a s = a.1*(t:ZMod P)+a.2+a.2 := by rw [← h]; unfold move; ring
  simpa only [hh,head] using bin_sum K (move a r) (move a s)

@[simp] lemma raw_low (K : ℕ) (a : ZMod P × ZMod P) (x : ℕ) (r : ZMod P) :
    (raw K a x r : ZMod P) = r := by simp [raw]

@[simp] lemma raw_high (K : ℕ) (a : ZMod P × ZMod P) (x : ℕ) (r : ZMod P) :
    raw K a x r / P = x+K+bin K (move a r) := by
  rw [raw,Nat.add_mul_div_left _ _ (pos P),Nat.div_eq_of_lt r.val_lt,zero_add]

lemma raw_ge (K : ℕ) (a : ZMod P × ZMod P) (x : ℕ) (r : ZMod P) :
    P*K ≤ raw K a x r := by
  exact (Nat.mul_le_mul_left P (by omega : K ≤ x+K+bin K (move a r))).trans
    (Nat.le_add_left _ _)

lemma carry (K : ℕ) (a : ZMod P × ZMod P) (h : r+s=(t : ZMod P))
    (x y : ℕ) : ∃ i ∈ pins K,
    (raw K a x r + raw K a y s)/P + i = x+y+3*K+head K a t+1 := by
  obtain ⟨i,hi,j,hj,hb⟩ := head_sum K a h
  rw [Nat.add_div (pos P),raw_high,raw_high]
  split
  · refine ⟨(1-j)*K+i,mem_pins (by omega) (by omega),?_⟩
    rw [Nat.sub_mul]; have hh := Nat.mul_le_mul_right K (show j≤1 by omega)
    rw [one_mul] at hh ⊢
    omega
  · refine ⟨(1-j)*K+(i+1),mem_pins (by omega) (by omega),?_⟩
    rw [Nat.sub_mul]; have hh := Nat.mul_le_mul_right K (show j≤1 by omega)
    rw [one_mul] at hh ⊢
    omega

end Erdos749.Inlet
