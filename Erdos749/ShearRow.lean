import Erdos749.ShearSphere

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-! A triangular array of independent modular rows. The prime moduli
serve only for counting, not for encoding any multiplicative group. -/

def modulus (i : ℕ) :=
  (Nat.exists_prime_lt_and_le_two_mul (2*radix i) (by have := radix_pos i; omega)).choose

lemma modulus_spec (i) :
    (modulus i).Prime ∧ 2*radix i < modulus i ∧ modulus i ≤ 4*radix i := by
  obtain ⟨hp,hl,hr⟩ := (Nat.exists_prime_lt_and_le_two_mul (2*radix i)
    (by have := radix_pos i; omega)).choose_spec
  exact ⟨hp,hl,by unfold modulus; omega⟩

instance modulus_prime (i) : Fact (modulus i).Prime := ⟨(modulus_spec i).1⟩

lemma modulus_mono : StrictMono modulus := by
  apply strictMono_nat_of_lt_succ
  intro i
  have he : radix (i+1) = radix i * 4 := by
    unfold radix
    rw [show 2*(i+1)+1 = 2*i+1+2 by omega,pow_add]; norm_num
  have := (modulus_spec i).2.2
  have := (modulus_spec (i+1)).2.1
  omega

lemma minor_exception {i j l a b c : ℕ} (hi : i < l) (hj : j < l) (hm : minor a b c i j ≠ 0)
    {r s : ℕ} (hr : l ≤ r) (hs : l ≤ s)
    (hu : (minor a b c i j : ZMod (modulus r)) = 0)
    (hv : (minor a b c i j : ZMod (modulus s)) = 0) : r = s := by
  by_contra ht
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd] at hu hv
  have hc := (Nat.coprime_primes (modulus_spec r).1 (modulus_spec s).1).mpr
    (modulus_mono.injective.ne ht)
  have he := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (hc.mul_dvd_of_dvd_of_dvd hu hv)
  have ha (t) (h : l ≤ t) : 2^(2*l)*2 ≤ modulus t := by
    rw [← pow_succ]
    exact (radix_mono h).trans (by have := (modulus_spec t).2.1; omega)
  have hx := (Nat.mul_le_mul (ha r hr) (ha s hs)).trans he
  nlinarith only [minor_small hi hj a b c,hx,sq_nonneg ((2:ℕ)^(2*l))]

abbrev Row (i : ℕ) := Fin i → ZMod (modulus i)
abbrev Table := ∀ i, Row i

def Y {i : ℕ} (r : Row i) (a : ℕ) : ZMod (modulus i) :=
  x i a + ∑ j : Fin i, r j * x j.val a

def fails (i a b c : ℕ) : Finset (Row i) :=
  univ.filter fun r => Y r a = Y r b ∧ Y r a = Y r c

lemma Y_sum {i a b c d : ℕ} {r : Row i} (he : aligned i a b c d)
    (hm : Y r a + Y r b = Y r c + Y r d) : x i a + x i b = x i c + x i d := by
  have hh : ∑ j : Fin i, (r j * x j.val a + r j * x j.val b) =
      ∑ j : Fin i, (r j * x j.val c + r j * x j.val d) := by
    apply sum_congr rfl
    intro j _
    rw [← mul_add,← mul_add,← Nat.cast_add,← Nat.cast_add,he j.val j.isLt]
  rw [sum_add_distrib,sum_add_distrib] at hh
  have ht : (↑(x i a + x i b) : ZMod (modulus i)) = ↑(x i c + x i d) := by
    unfold Y at hm
    push_cast
    linear_combination hm - hh
  have hu (p q) : x i p + x i q < modulus i := by
    have := x_lt i p
    have := x_lt i q
    have := (modulus_spec i).2.1
    omega
  have hx := congrArg ZMod.val ht
  simpa only [ZMod.val_natCast_of_lt (hu _ _)] using hx

lemma Y_inj {i a b : ℕ} {r : Row i} (h : ∀ j < i, x j a = x j b)
    (he : Y r a = Y r b) : x i a = x i b := by
  have hh := Y_sum (a := a) (b := a) (c := b) (d := a) (r := r)
    (fun j hj => by rw [h j hj]) (by rw [he])
  omega

def offset {i : ℕ} (r : Row i) (s t : Fin i) (u v : ZMod (modulus i)) : Row i :=
  fun j => r j + (if s = j then u else 0) + (if t = j then v else 0)

lemma shift_Y {i} (r : Row i) (s t : Fin i) (u v : ZMod (modulus i)) (p : ℕ) :
    Y (offset r s t u v) p = Y r p + u*x s.val p + v*x t.val p := by
  simp only [Y,offset,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq,mem_univ,ite_true]
  ring

lemma two_by_two {K : Type} [Field K] {a b c d u v : K}
    (h : a*d-b*c ≠ 0) (h₁ : u*a+v*b = 0) (h₂ : u*c+v*d = 0) : u = 0 ∧ v = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show u*(a*d-b*c) = 0 by linear_combination d*h₁ - b*h₂)).resolve_right h
  · apply (mul_eq_zero.mp (show v*(a*d-b*c) = 0 by linear_combination a*h₂ - c*h₁)).resolve_right h

end Erdos749.Shear
