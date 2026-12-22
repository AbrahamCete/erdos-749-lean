import Erdos749.LagoonArsenal

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

open Reef
open Trellis (Sized)

structure Flight (m N R v w d j : ℕ) (X U : Finset ℕ) : Prop where
  large : 100000000 ≤ m
  floor : 4^m ≤ N
  ceil : N ≤ 4^(m+1)
  width : N = R*v
  scale : v*4^(w+d) ≤ R
  step : w ≤ m/1000
  premium : j+9 ≤ m/5000
  top : Sits (4^w) U
  mass : U.card ≤ 2^(w+j)
  terminal : Sits (R*R) X
  flat : Level R X 64

namespace Flight
variable {X U : Finset ℕ} (h : Flight m N R v w d j X U)
include h

lemma pos : 0 < N := lt_of_lt_of_le (by positivity) h.floor

lemma rv : 0 < R ∧ 0 < v := by
  have hh := h.pos
  rw [h.width] at hh
  exact ⟨Nat.pos_of_mul_pos_right hh,Nat.pos_of_mul_pos_left hh⟩

lemma inside : N*4^w ≤ R*R := by
  rw [h.width,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left v
    (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_add_right w d))).trans h.scale)

lemma save : v*2^(w+d) ≤ 2^(m+1) := by
  have he : (v*2^(w+d))^2 ≤ (2^(m+1))^2 := by
    calc
      _ = v*(v*4^(w+d)) := by
        rw [mul_pow,←pow_mul,mul_comm (w+d),pow_mul];ring
      _ ≤ v*R := Nat.mul_le_mul_left v h.scale
      _ = N := by rw [h.width,mul_comm]
      _ ≤ _ := h.ceil.trans_eq (by rw [←pow_mul,mul_comm (m+1),pow_mul]; rfl)
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) he

lemma size (t : ℕ) : (view N X U t).card * 2^d ≤ 2^(m+(j+8)) := by
  apply (Nat.mul_le_mul_right _ (view_size h.flat h.width h.rv.2)).trans
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.mass))).trans
  calc
    _ = v*2^(w+d) * (2^j * 128) := by rw [pow_add,pow_add];ring
    _ ≤ 2^(m+1) * (2^j * 128) := Nat.mul_le_mul_right _ h.save
    _ = _ := by rw [pow_succ,pow_add,pow_add];ring

lemma far_size (hfar : ¬R ≤ v * 2^(m/16)) (t : ℕ) :
    (view N X U t).card ≤ 2^(m-m/70) := by
  have hs : v*2^(m/32) ≤ 2^(m+1) := by
    have H : (v*2^(m/32))^2 ≤ (2^(m+1))^2 := by
      calc
        _ = v*(v*2^(m/32*2)) := by rw [mul_pow,←pow_mul];ring
        _ ≤ v*(v*2^(m/16)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (by omega)))
        _ ≤ v*R := Nat.mul_le_mul_left _ (le_of_not_ge hfar)
        _ = N := by rw [h.width,mul_comm]
        _ ≤ _ := h.ceil.trans_eq (by rw [←pow_mul,mul_comm (m+1),pow_mul];rfl)
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) H
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(m/32))
  apply (Nat.mul_le_mul_right _ (view_size h.flat h.width h.rv.2)).trans
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.mass))).trans
  calc
    _ = v*2^(m/32) * 2^(w+j+7) := by rw [pow_add (2:ℕ) (w+j)];ring
    _ ≤ 2^(m+1) * 2^(w+j+7) := Nat.mul_le_mul_right _ hs
    _ ≤ _ := by
      rw [←pow_add,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have := h.premium
      have := h.large
      have := h.step
      omega

end Flight

end Erdos749.Lagoon
