import Erdos749.CedarShuttle

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Restore the canonical code after each consumed unit. Splitting
the bit length in two makes the accumulated space cost logarithmic. -/

variable {U V : Bars} {B S : ℕ}

lemma Switch.reel {A : ℕ} (C : Code L H B) (hs : Switch L B H M S t) (hm : 1 ≤ M) (hS : 2 ≤ S)
    (hb : B ≤ A) (hu : Spells L (A+1) n U) (hx : min n M ≤ 2^H) (hy : n ≤ M^2) :
    Run L (4*A+1) (S+4*A+1) (2*t+1) U := by
  have he (p : Rod) (hp : p ∈ U) :
      Run L (3*B) (S+2*B) (2*t+1) [p] := by
    have hh := (size_le_width hp).trans hu.size.le
    exact hs.split C hm hS (hu.good _ hp) ((min_le_min_right _ hh).trans hx) (hh.trans hy)
  have hh := hu.many
  clear hu
  induction U with
  | nil => exact Run.nil
  | cons p U ih =>
    rw [List.length_cons] at hh
    exact Run.append (U:=[p]) (he p (by simp))
      (ih (fun q hq => he q (List.mem_cons_of_mem _ hq)) (by omega))
      (by omega) le_rfl (by omega) le_rfl

lemma Switch.extend {A G : ℕ} (C : Code L H B) (hs : Switch L B H M S t) (hm : 1 ≤ M) (hS : B+1 ≤ S)
    (hb : B ≤ A) (hg : min (2^G) M ≤ 2^H) :
    Switch L A G (M^2) (S+8*A+4) (M^2*(2*(2*t+1))) := by
  intro U V n hu hv hx hy
  have : 1 ≤ B := C.one
  have hx' := (min_le_min_right _ hx).trans hg
  have hv' : Spells L (A+1) n V.reverse :=
    ⟨by simpa using hv.size,by simpa using hv.many,fun _ hp => hv.good _ (List.mem_reverse.mp hp)⟩
  obtain ⟨F,hF⟩ := hs.reel C hm (by omega) hb hu hx' hy
  obtain ⟨G,hG⟩ := hs.reel C hm (by omega) hb hv' hx' hy
  have he := lean_weave hF hG (by omega) hu.size hv'.size
  rw [List.reverse_reverse] at he
  exact he.pad (by omega) (Nat.mul_le_mul_right _ hy)

lemma Switch.double (C : Code L H B) (hs : Switch L B H M S t) (hm : 1 ≤ M) (hS : B+1 ≤ S) :
    Switch L B H (M^2) (S+8*B+4) (M^2*(2*(2*t+1))) :=
  hs.extend C hm hS le_rfl (min_le_left _ _)

lemma switch_duration (hu : 1 ≤ u) :
    (2^u)^2 * (2*(2*2^(6*u)+1)) ≤ 2^(6*(u+u)) := by
  have he : 2*(2*2^(6*u)+1) ≤ 2^(6*u+3) := by
    rw [pow_add]
    have := Nat.one_le_two_pow (n:=6*u)
    omega
  apply (Nat.mul_le_mul_left ((2^u)^2) he).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem switching (C : Code L H B) (hl : 2 ≤ L) (e : ℕ) :
    Switch L B H (2^(2^e)) ((e+1)*(8*B+4)) (2^(6*2^e)) := by
  induction e with
  | zero =>
    intro U V n hu hv _ hy
    simp at hy
    have hu' := hu.many
    have hv' := hv.many
    have hm := local_move (hu.size.trans hv.size.symm) (hu.size.le.trans (hy.trans hl))
    exact (Route.single hm hu' hv').pad (by omega) Nat.one_le_two_pow
  | succ e ih =>
    intro U V n hu hv hx hy
    have hh := ih.double C Nat.one_le_two_pow
      (by have := Nat.le_mul_of_pos_left (8*B+4) (by omega : 0 < e+1); omega)
      hu hv hx (by rwa [← pow_mul,← pow_succ])
    apply hh.pad
    · rw [add_mul (e+1),one_mul]; omega
    · rw [pow_succ 2 e, mul_two]
      simpa only [← pow_mul, mul_two (2^e)] using switch_duration (u:=2^e) Nat.one_le_two_pow

end Erdos749.Cedar
