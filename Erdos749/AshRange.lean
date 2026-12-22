import Erdos749.AshSlope

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Use one finite coefficient range simultaneously for many fields.
The factor two per column absorbs rounding, without requiring the
range length to be divisible by the field sizes.
-/

abbrev Access (k L : ℕ) := Fin k → Fin L

def shadow (p : ℕ) (a : Access k L) := fun i => ((a i).val : ZMod p)

def liftPair (p : ℕ) (a : Access k L) :
    (Fin k → ZMod p) × Access k (L/p+1) :=
  (shadow p a,fun i => ⟨(a i).val/p,Nat.lt_succ_of_le (Nat.div_le_div_right (a i).isLt.le)⟩)

lemma uniq (p : ℕ) : Function.Injective (liftPair (L:=L) (k:=k) p) := by
  intro a b hab
  funext i
  have hh : (a i).val / p = (b i).val / p :=
    congrArg (fun x => (x.2 i).val) hab
  have he : ((a i).val : ZMod p) = (b i).val := congrArg (fun x => x.1 i) hab
  apply Fin.ext
  have hm : (a i).val % p = (b i).val % p :=
    (ZMod.natCast_eq_natCast_iff ..).mp he
  rw [← Nat.div_add_mod (a i).val p,hh,hm,Nat.div_add_mod]

lemma range_cost [Fact p.Prime] (hp : p ≤ L)
    (F : (Fin k → ZMod p) → ℝ) (hf : ∀ a, 0 ≤ F a) :
    (𝔼 a : Access k L, F (shadow p a)) ≤ 2^k * 𝔼 a, F a := by
  have h₀ : 0 < p := (Fact.out : Nat.Prime p).pos
  have hu : 0 < L := h₀.trans_le hp
  have hs : ∑ a : Access k L, F (shadow p a) ≤
      ∑ a : (Fin k → ZMod p) × Access k (L/p+1), F a.1 :=
    sum_le_sum_of_injOn (liftPair p) (uniq p).injOn (subset_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => hf _)
  rw [Fintype.sum_prod_type] at hs
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hs
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,Nat.cast_pow]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : ((L/p+1:ℕ):ℝ)^k * (p:ℝ)^k ≤ 2^k * (L:ℝ)^k := by
    rw [← mul_pow,← mul_pow]
    have hh := Nat.div_mul_le_self L p
    have hu' : (L/p+1)*p ≤ 2*L := by rw [add_mul];omega
    exact_mod_cast Nat.pow_le_pow_left hu' k
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (p:ℝ)^k)).trans ?_
  rw [mul_right_comm, mul_right_comm (2^k:ℝ)]
  exact mul_le_mul_of_nonneg_right he (sum_nonneg fun a _ => hf a)

def loss (L : ℕ) : ℝ := 1/(4*(L:ℝ))

theorem reduce [NeZero d] [Fact p.Prime] (hp : p ≤ L)
    {w : Fin k → Fin d → ZMod p} (hw : ∀ i, Function.Injective (w i))
    (hk : 16*L^3*2^k ≤ d^k)
    (f : Access k L → ZMod p → ℝ) (hf : ∀ a z, 0 ≤ f a z ∧ f a z ≤ 1) :
    ∃ x : Fin k → Fin d, (𝔼 a, f a (dot w (shadow p a) x)) ≤
      (𝔼 a, 𝔼 z, f a z) + loss L := by
  have hl := (Fact.out : Nat.Prime p).pos.trans_le hp
  have : NeZero L := ⟨hl.ne'⟩
  apply distinguish (fun a => dot w (shadow p a)) (by unfold loss;positivity) _ f hf
  rw [ZMod.card]
  have hh := (range_cost hp (fun a => bias (dot w a)) (fun _ => bias_nn _)).trans
    (mul_le_mul_of_nonneg_left (slopes hw) (by positivity))
  refine (mul_le_mul (Nat.cast_le.mpr hp) hh (by exact expect_nonneg fun _ _ => bias_nn _)
    (by positivity : 0 ≤ (L:ℝ))).trans ?_
  unfold loss
  have hd : 0 < d := NeZero.pos _
  have hx : (16:ℝ)*L^3*2^k ≤ (d:ℝ)^k := by exact_mod_cast hk
  field_simp
  linarith only [hx]

end Erdos749.Ash
