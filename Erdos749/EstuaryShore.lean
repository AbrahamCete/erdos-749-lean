import Erdos749.EstuaryRows

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {N₀ : Ω → Finset Ω}

/-- Two arrays, one for each arm. -/
abbrev Draw (Ω : Type) (t : ℕ) := (Fin t → Ω) × (Fin t → Ω)

def EmptyHit (N₀ : Ω → Finset Ω) (D : Draw Ω m) :=
  ∀ i j, D.2 j ∉ N₀ (D.1 i)

def lost (N₀ : Ω → Finset Ω) (D : Draw Ω m) : ℝ :=
  if EmptyHit N₀ D then 1 else 0

lemma empty_bound (G : Balanced N₀ d) (hm : 2*m*d ≤ Fintype.card Ω) :
    ∑ D : Draw Ω m, lost N₀ D ≤
      exp (-(m:ℝ)^2 * d / (4*Fintype.card Ω)) * Fintype.card (Draw Ω m) := by
  let c : ℝ := Fintype.card Ω
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ (∑ X : Fin m → Ω, exp (-((m:ℝ)/c) * (pool N₀ X).card)) * c^m := by
        rw [sum_mul]
        apply sum_le_sum
        intro X _
        have he (Y : Fin m → Ω) : EmptyHit N₀ (X,Y) ↔ ∀ j, Y j ∉ pool N₀ X := by
          unfold EmptyHit
          rw [forall_comm]
          simp [pool]
        simpa only [lost,he] using away_bound (pool N₀ X) m
    _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right (reservoir G hm (le_refl m))
          (show 0 ≤ c^m by unfold c;positivity)).trans_eq ?_
        rw [mul_pow,←exp_nat_mul,Fintype.card_prod,Fintype.card_pi_const,Nat.cast_mul,
          Nat.cast_pow,show -((m:ℝ)^2) * d / (4*Fintype.card Ω) =
            m * (-((m:ℝ)/Fintype.card Ω)*d/4) by ring]
        unfold c
        ring

def initial (h : m ≤ t) (D : Draw Ω t) : Draw Ω m :=
  (D.1 ∘ Fin.castLE h,D.2 ∘ Fin.castLE h)

omit [Fintype Ω] [Nonempty Ω] in
lemma cut_join (D : Draw Ω m) (E : Draw Ω k) :
    initial (Nat.le_add_right m k)
      (Fin.append D.1 E.1,Fin.append D.2 E.2) = D := by
  apply Prod.ext <;> funext i <;>
    simp [initial,show Fin.castLE (Nat.le_add_right m k) i = Fin.castAdd k i from rfl]

omit [Nonempty Ω] in
lemma prefix_sum (h : m ≤ t) (f : Draw Ω m → ℝ) :
    ∑ D : Draw Ω t, f (initial h D) =
      (∑ D, f D) * Fintype.card (Draw Ω (t-m)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  let a := Fin.appendEquiv (α:=Ω) m k
  let e : (Draw Ω m × Draw Ω k) ≃ Draw Ω (m+k) :=
    (Equiv.prodProdProdComm ..).trans (Equiv.prodCongr a a)
  rw [← e.sum_comp,Fintype.sum_prod_type,add_tsub_cancel_left,sum_mul]
  apply sum_congr rfl
  intro D _
  have he (E : Draw Ω k) : initial h (e (D,E)) = D := cut_join D E
  simp [he,mul_comm]

lemma shore (G : Balanced N₀ d) (hc : Fintype.card Ω = K^2*d)
    (hk : 16*k ≤ K) (h : 8*k*K ≤ t) :
    ∑ D : Draw Ω t, lost N₀ (initial h D) ≤
      exp (-16*(k:ℝ)^2) * Fintype.card (Draw Ω t) := by
  have hm : 2*(8*k*K)*d ≤ Fintype.card Ω := by
    rw [hc,← mul_assoc,show 2*(8*k)=16*k by ring,sq]
    gcongr
  have hp := Fintype.card_pos (α:=Ω)
  rw [hc] at hp
  have hd : 0 < d := Nat.pos_of_mul_pos_left hp
  have hK : 0 < K := Nat.pos_of_ne_zero (by intro h';rw [h'] at hp;simp at hp)
  have he : -(↑(8*k*K:ℕ):ℝ)^2 * d / (4*Fintype.card Ω) = -16*(k:ℝ)^2 := by
    rw [hc]
    push_cast
    field_simp
    ring
  have hl := empty_bound G hm
  rw [he] at hl
  rw [prefix_sum]
  refine (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_assoc,← Nat.cast_mul]
  congr 2
  simp only [Draw,Fintype.card_prod,Fintype.card_pi_const]
  rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le h]

end Erdos749.Estuary
