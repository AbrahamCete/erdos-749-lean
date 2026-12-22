import Erdos749.EstuaryBasin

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

def pool (N₀ : Ω → Finset Ω) (X : Fin k → Ω) := univ.biUnion (fun i => N₀ (X i))

omit [Fintype Ω] [Nonempty Ω] in
lemma pool_cons (N₀ : Ω → Finset Ω) (x : Ω) (X : Fin k → Ω) :
    pool N₀ (Fin.cons x X : Fin (k+1) → Ω) = pool N₀ X ∪ N₀ x := by
  ext y
  simp [pool,Fin.exists_fin_succ,or_comm]

omit [Nonempty Ω] in
lemma pool_size (G : Balanced N₀ d) (X : Fin k → Ω) :
    (pool N₀ X).card ≤ k*d := by
  apply card_biUnion_le.trans
  simp [G.rows]

/-- Sum the row potential on all arrays, without a probability-space
construction. -/
lemma reservoir (G : Balanced N₀ d) (hm : 2*m*d ≤ Fintype.card Ω) (hk : k ≤ m) :
    ∑ X : Fin k → Ω, exp (-((m:ℝ)/Fintype.card Ω) * (pool N₀ X).card) ≤
      ((Fintype.card Ω:ℝ) * exp (-((m:ℝ)/Fintype.card Ω)*d/4))^k := by
  induction k with
  | zero => simp [pool]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Ω)).sum_comp,Fintype.sum_prod_type,
      Finset.sum_comm,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro X _
    change ∑ x, exp (-((m:ℝ)/Fintype.card Ω) * (pool N₀ (Fin.cons x X : Fin (k+1) → Ω)).card) ≤ _
    simp_rw [pool_cons]
    exact contract G hm _ ((pool_size G X).trans (Nat.mul_le_mul_right _ (by omega)))

omit [Nonempty Ω] in
lemma away_size (V : Finset Ω) (m : ℕ) :
    ((univ : Finset (Fin m → Ω)).filter (fun Y => ∀ j, Y j ∉ V)).card =
      (Fintype.card Ω - V.card)^m := by
  let e : {Y : Fin m → Ω // ∀ j, Y j ∉ V} ≃ (Fin m → ↥(univ \ V)) :=
    ⟨fun y j => ⟨y.val j,mem_sdiff.mpr ⟨mem_univ _,y.property j⟩⟩,
      fun y => ⟨fun j => (y j).val,fun j => (mem_sdiff.mp (y j).property).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_pi_const,Fintype.card_coe,
    card_sdiff_of_subset (subset_univ _),card_univ]

lemma away_bound (V : Finset Ω) (m : ℕ) :
    ∑ Y : Fin m → Ω, (if (∀ j, Y j ∉ V) then (1:ℝ) else 0) ≤
      exp (-((m:ℝ)/Fintype.card Ω)*V.card) * (Fintype.card Ω:ℝ)^m := by
  rw [sum_boole,away_size,Nat.cast_pow,Nat.cast_sub (card_le_univ V)]
  have hc : (0:ℝ) < Fintype.card Ω := by positivity
  have he : (Fintype.card Ω:ℝ) - V.card ≤
      exp (-((V.card:ℝ)/Fintype.card Ω)) * Fintype.card Ω := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) hc.le)
    rw [add_mul,neg_mul,div_mul_cancel₀ _ hc.ne',one_mul]
    exact le_of_eq (by ring)
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast card_le_univ V)) he m).trans_eq ?_
  rw [mul_pow,← exp_nat_mul]
  congr 2
  ring

end Erdos749.Estuary
