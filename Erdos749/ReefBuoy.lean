import Erdos749.ReefPier

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Erdos749.Reef.Dial
variable {g : Pattern d n} {I : Finset (Fin n)} {e : Fin n → ℕ}
  {U : Bool → Fin n → Finset ℕ} {X : Bool → Finset F} {τ : Bool → Fin n → F}
  {b : Bool}

lemma press_sum (ρ : Fin n → ℕ) {x : Fin n → ℕ}
    (hx : ∀ i, x i ∈ slice U I b i) :
    press ρ (bump I e) x = ∑ i ∈ I, weight ρ (bump I e) i * x i := by
  refine (sum_subset (subset_univ I) ?_).symm
  intro i _ hi
  specialize hx i
  simp [slice,hi] at hx
  rw [hx,mul_zero]

lemma spin_sum (c : Cyclic a R) (M : ℕ) (I : Finset (Fin n)) (x : Fin n → ℕ) :
    spin c M (∑ i ∈ I, x i) = ∏ i ∈ I, spin c M (x i) := by
  induction I using Finset.induction_on with
  | empty => simp [spin,c.zero]
  | @insert i I hi ih => rw [sum_insert hi,prod_insert hi,Dial.add,ih]

lemma spin_leg [NeZero R] (hg : Fine g k) (hm : 0 < m)
    (hR : R = 3^(m*d)-1) (c : Cyclic (m*d) R)
    {x : Fin n → ℕ} (hx : ∀ i, x i ∈ slice U I b i) :
    spin c (circumference (g.radix m) I) (press (g.radix m) (bump I e) x) =
    sweep m (vent g I e) (fun i => spin c (g.radix m i) (x i)) := by
  rw [press_sum _ hx,spin_sum,sweep]
  apply prod_congr rfl
  intro i hi
  change _ = _ ^ (cog g e i).eval (3^m)
  rw [cog_weight hg hm,zpow_natCast,← repeat_word,← merge c
    (circumference_div (g.radix m) I hi) (bisects hg hm hR I)]
  have he : circumference (g.radix m) I / g.radix m i =
      ∏ j ∈ I.erase i, g.radix m j := by
    rw [circumference,← mul_prod_erase _ _ hi,
      Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt (rad_gt hg hm i))]
  rw [he,weight_bump,mul_assoc]

def Allowed (g : Pattern d n) (c : Cyclic (m*d) R) (X : Bool → Finset F)
    (τ : Bool → Fin n → F) (U : Bool → Fin n → Finset ℕ) :=
  ∀ b i, ∀ x ∈ U b i, level m g i (X b) (τ b i) (spin c (g.radix m i) x)

theorem display [NeZero R] (hg : Fine g k) (hm : 0 < m)
    (hR : R = 3^(m*d)-1) (c : Cyclic (m*d) R) (h : Allowed g c X τ U)
    (I : Finset (Fin n)) (e : Fin n → ℕ) (b : Bool)
    {x : ℕ} (hx : x ∈ clipTo (circumference (g.radix m) I) (leg (g.radix m) U I e b)) :
    spin c (circumference (g.radix m) I) x ∈ scene m (vent g I e) (X b) (τ b) := by
  obtain ⟨y,hy,rfl⟩ := clip_mem.mp hx
  rw [(eq_iff c (NeZero.pos _) (bisects hg hm hR I)).mpr (Nat.mod_modEq ..)]
  obtain ⟨u,hu,rfl⟩ := (leg_mem ..).mp hy
  refine mem_filter.mpr ⟨(skybox_mem (Nat.mul_pos hm g.pos)).mpr
    ⟨nz c _ _,home ..⟩,_,(spin_leg hg hm hR c hu).symm,?_⟩
  intro i hi
  change i ∈ I at hi
  exact h b i _ (by simpa only [slice,hi,↓reduceIte] using hu i)

end Erdos749.Reef
