import Erdos749.TimberInk

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

abbrev Label := ℕ → ℕ
abbrev DrawInk (S : Finset ℕ) (c : ℕ) := (i : S) → Fin c

def label (S : Finset ℕ) (c : ℕ) (f : DrawInk S c) : Label :=
  fun i => if h : i ∈ S then (f ⟨i,h⟩).val else 0

def choices (S : Finset ℕ) (x y : Label) :=
  ∏ i ∈ S, if x i = y i then (2:ℕ) else 1

lemma choices_bounds (S : Finset ℕ) (x y : Label) :
    1 ≤ choices S x y ∧ choices S x y ≤ 2^S.card := by
  unfold choices
  rw [← prod_const_one (s := S) (M := ℕ), ← prod_const]
  constructor <;> apply Finset.prod_le_prod <;> intro i hi <;> simp only [prod_const_one] <;>
    split <;> decide

lemma choices_mono {S T : Finset ℕ} (h : S ⊆ T) (x y : Label) :
    choices S x y ≤ choices T x y := by
  unfold choices
  exact Finset.prod_le_prod_of_subset_of_one_le h (fun i _ _ => by split <;> decide)

lemma single_mark (hc : 0 < c) (a : ℕ) :
    (𝔼 k : Fin c, if k.val = a then (256:ℝ) else 1) ≤ exp (256/c) := by
  have hp : (0:ℝ) < c := by exact_mod_cast hc
  apply le_trans _ (add_one_le_exp _)
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,div_le_iff₀ hp,add_mul,
    div_mul_cancel₀ _ hp.ne',one_mul]
  let T := (univ : Finset (Fin c)).filter fun i => i.val = a
  have ht : T.card ≤ 1 := card_le_one.mpr (fun x hx y hy => Fin.ext
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  calc
    _ ≤ ∑ i : Fin c, ((if i.val = a then (256:ℝ) else 0)+1) := by
      exact sum_le_sum (fun _ _ => by split <;> norm_num)
    _ = (T.card:ℝ)*256+c := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,
        card_univ,Fintype.card_fin,mul_one]
    _ ≤ _ := by linarith [show (T.card:ℝ) ≤ 1 by exact_mod_cast ht]

lemma flexible_pi {Ω ι : Type} [Fintype Ω] [Fintype ι] [h : Fintype (ι → Ω)]
    (f : ι → Ω → ℝ) :
    (𝔼 w : ι → Ω, ∏ i, f i (w i)) = ∏ i, 𝔼 z, f i z := by
  let g : Fintype (ι → Ω) := @Pi.instFintype ι (fun _ => Ω)
    (fun _ _ => Classical.propDecidable _) inferInstance (fun _ => inferInstance)
  rw [Subsingleton.elim h g]
  exact avg_pi f

lemma expectation (S : Finset ℕ) (hc : 0 < c) (y : Label) :
    (𝔼 f : DrawInk S c, (choices S (label S c f) y:ℝ)^8) ≤
      exp (S.card*(256/c)) := by
  let Z (i : S) (j : Fin c) : ℝ := if j.val = y i then 256 else 1
  have he (f : DrawInk S c) :
      (choices S (label S c f) y:ℝ)^8 = ∏ i : S, Z i (f i) := by
    rw [choices, Nat.cast_prod, ← Finset.prod_pow, prod_subtype S (fun _ => Iff.rfl)]
    apply prod_congr rfl
    intro i _
    simp only [label, Z, dite_eq_left i.property]
    split <;> norm_num
  have ht := flexible_pi Z
  simp_rw [he]
  refine ht.le.trans ?_
  rw [exp_nat_mul, ← Fintype.card_coe S, ← card_univ, ← prod_const]
  exact real_prod_le _ (fun i => by
    exact expect_nonneg (fun _ _ => by unfold Z; split <;> norm_num)) (fun i => single_mark hc _)

end Erdos749.Timber
