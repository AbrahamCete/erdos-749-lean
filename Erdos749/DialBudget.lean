import Erdos749.DialNet

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}

def charge (M T : ℕ) := exp (-((M:ℝ)^2)/(2056*(T:ℝ)^128))

lemma charge_small (hM : 0 < M) (hT : 0 < T) (h : (10^8*T^128)^2 ≤ M) :
    (M:ℝ)^(5*M) * charge M T < 1 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have ht : 0 < (T:ℝ)^128 := by positivity
  have hr : 10^8*(T:ℝ)^128 ≤ √M := by
    apply (Real.le_sqrt (by positivity) hm.le).mpr
    exact_mod_cast h
  have hq : 20560*(T:ℝ)^128 < √M := by
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) ht) hr
  have hl : log M ≤ 2*√M := by
    have := Real.log_le_sub_one_of_pos (sqrt_pos_of_pos hm)
    rw [log_sqrt hm.le] at this
    linarith
  have hu : 5*(M:ℝ)*log M < (M:ℝ)^2/(2056*(T:ℝ)^128) := by
    rw [lt_div_iff₀ (by positivity)]
    calc
      _ ≤ 5*(M:ℝ)*(2*√M)*(2056*(T:ℝ)^128) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity))
          (by positivity)
      _ = ((M:ℝ)*√M)*(20560*(T:ℝ)^128) := by ring
      _ < ((M:ℝ)*√M)*√M := mul_lt_mul_of_pos_left hq (by positivity)
      _ = (M:ℝ)^2 := by rw [mul_assoc,Real.mul_self_sqrt hm.le,sq]
  unfold charge
  rw [← Real.exp_log (pow_pos hm (5*M)),Real.log_pow,← Real.exp_add,Real.exp_lt_one_iff]
  push_cast
  rw [neg_div]
  linarith

def trials (p M R T : ℕ) := (univ : Finset (Fin T)) ×ˢ (net p M R) ×ˢ net p M R

lemma budget (h : Layout p M R T) :
    ((trials p M R T).card:ℝ) * charge M T < 1 := by
  apply lt_of_le_of_lt _ (charge_small h.pos h.many h.large)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  norm_cast
  rw [trials,card_product,card_product,card_univ,Fintype.card_fin]
  have hu := net_size p M R h.base
  calc
    _ ≤ M*(M^(2*M)*M^(2*M)) := Nat.mul_le_mul h.ink (Nat.mul_le_mul hu hu)
    _ = M^(1+(2*M+2*M)) := by rw [pow_add,pow_add,pow_one]
    _ ≤ _ := Nat.pow_le_pow_right h.pos (by have := h.pos; omega)

variable [Fact p.Prime]

namespace Layout
variable (h : Layout p M R T)
include h

lemma chances (c : Fin T) (x y : ZMod p) :
    Safe (fun f => ∃ a ∈ h.openSet c x y, Win (h.needed c x y) c a f) (charge M T) := by
  apply (painting (S:=h.openSet c x y) (L:=h.needed c x y) (fun a _ => h.needed_size c x y a) (h.needed_bound c x y) c).weaken
  have hh : (M:ℝ)^2 ≤ 8*((h.openSet c x y).card:ℝ) := by exact_mod_cast h.open_size c x y
  have := h.many
  apply exp_le_exp.mpr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (T:ℝ)^128 by positivity)]

lemma draw :
    ∃ f : Dye p T, ∀ c : Fin T, ∀ x ∈ net p M R, ∀ y ∈ net p M R,
      ∃ a ∈ h.openSet c x y, Win (h.needed c x y) c a f := by
  let _ : Nonempty (Fin T) := ⟨⟨0,h.many⟩⟩
  let P (k : Fin T × ZMod p × ZMod p) (f : Dye p T) :=
    ∃ a ∈ h.openSet k.1 k.2.1 k.2.2, Win (h.needed k.1 k.2.1 k.2.2) k.1 a f
  obtain ⟨f,hf⟩ := (safe_each (trials p M R T) P
    (fun k _ => h.chances k.1 k.2.1 k.2.2)).choose (budget h)
  exact ⟨f,fun c x hx y hy => hf (c,x,y)
    (mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hx,hy⟩⟩)⟩

end Layout

end Erdos749.Dial
