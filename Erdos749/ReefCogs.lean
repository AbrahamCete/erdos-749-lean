import Erdos749.ReefPin
import Erdos749.ReefLetter

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Polynomial

def cog (g : Pattern d n) (e : Fin n → ℕ) (i : Fin n) :=
  ∏ j ∈ univ.erase i, (g.part j)^(e j)

variable {g : Pattern d n} {I : Finset (Fin n)} {e : Fin n → ℕ}

lemma cog_dvd (g : Pattern d n) (h : ∀ i, e i ≤ K) (i : Fin n) :
    cog g e i ∣ pole g i ^ K := by
  rw [cog,pole,← prod_pow]
  exact prod_dvd_prod_of_dvd _ _ fun j _ => pow_dvd_pow _ (h j)

def vent (g : Pattern d n) (I : Finset (Fin n)) (e : Fin n → ℕ) : Ports g where
  mask := I
  mult := cog g e
  open_port i _ := by
    refine ⟨d^(univ.sup e + 1),pow_pos g.pos _,((pole_latch g i).pow _).of_dvd ?_⟩
    rw [pow_succ]
    exact mul_dvd_mul (cog_dvd _ (fun j => le_sup (f := e) (mem_univ j)) _) dvd_rfl

lemma cog_weight (hg : Fine g k) (hm : 0 < m) (e : Fin n → ℕ) (i : Fin n) :
    (cog g e i).eval (3^m) = ↑(weight (g.radix m) e i) := by
  simp [weight,cog,eval_prod,g.radix_cast hg hm]

lemma latch_mod {x y : ℕ} (a b : ℤ)
    (h : a*M + b*N = D) (he : N*x ≡ N*y [MOD M]) : D*x ≡ D*y [MOD M] := by
  apply Int.natCast_modEq_iff.mp
  have ht := Int.natCast_modEq_iff.mpr he
  rw [Nat.cast_mul,Nat.cast_mul] at ht
  rw [Nat.cast_mul,Nat.cast_mul,← h,add_mul,add_mul,mul_assoc b,mul_assoc b]
  have z (x : ℕ) : a*M*x ≡ 0 [ZMOD (M:ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr ((dvd_mul_left ..).trans (dvd_mul_right ..))
  exact ((z x).trans (z y).symm).add (ht.mul_left b)

theorem pin (hg : Fine g k) (hm : 0 < m) (h : ∀ i, bump I e i ≤ K) :
    Pin (g.radix m) I e (d^K) := by
  intro i _ x y he
  obtain ⟨a,b,ha⟩ := (((pole_latch g i).pow K).of_dvd
    (cog_dvd g h i)).specialize (3^m)
  rw [cog_weight hg hm,←g.radix_cast hg hm] at ha
  exact latch_mod a b ha he

lemma full_span (hg : Fine g k) (hm : 0 < m) :
    circumference (g.radix m) univ = 3^(m*d)-1 := by
  apply (Nat.cast_injective (R := ℤ))
  rw [circumference,Nat.cast_prod,Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (3:ℕ))),
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  simp_rw [g.radix_cast hg hm]
  rw [← eval_prod,g.all,eval_sub,eval_pow,eval_X,eval_one]

lemma bisects (hg : Fine g k) (hm : 0 < m) (hR : R = 3^(m*d)-1)
    (I : Finset (Fin n)) : circumference (g.radix m) I ∣ R := by
  rw [hR,← full_span hg hm]
  exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)

end Erdos749.Reef
