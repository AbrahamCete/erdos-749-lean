import Erdos749.MosaicEight

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! Centred coefficients of the product-of-shades kernel. A nonzero
coefficient has no isolated vertices: every one belongs to a reflected
subset of size at least eight. No product of error bounds is needed. -/

variable {X Y S T A U : V} {n i j m R : ℕ} {a : Coin} {δ ε : ℝ}

def cover (X : V) :=
  ∀ i ∈ X, ∃ U ⊆ X, i ∈ U ∧ 8 ≤ U.card ∧ Quint.Mirror U

def signed (X : V) :=
  ∑ Y ∈ X.powerset, (-1:ℝ)^(X.card+Y.card) * mass Y

lemma reflected (X : V) (n) : Quint.Sym n (Quint.reps n X) := by
  intro i hi
  obtain ⟨hb,h₁,h₂⟩ := mem_filter.mp hi
  have he := Nat.lt_succ_iff.mp (mem_range.mp hb)
  exact ⟨he,mem_filter.mpr ⟨mem_range.mpr (by omega),h₂,by rwa [Nat.sub_sub_self he]⟩⟩

lemma unchanged_away
    (hu : ¬∃ U ⊆ insert i X, i ∈ U ∧ 8 ≤ U.card ∧ Quint.Mirror U) :
    mass (insert i X) = mass X := by
  rw [mass_prod X (values_mono (subset_insert i X)),mass]
  refine prod_congr rfl fun n _ => ?_
  by_cases hn : r (insert i X) n < 8
  · rw [shade,ite_eq_left hn,shade,ite_eq_left ((rmono (subset_insert _ _) n).trans_lt hn)]
  have he : i ∉ Quint.reps n (insert i X) := fun h =>
    hu ⟨_,reps_small _ _,h,by rw [Quint.reps_card]; exact Nat.not_lt.mp hn,_,reflected _ _⟩
  have hh : Quint.reps n (insert i X) ⊆ X := by
    intro j hj
    exact (mem_insert.mp (reps_small _ _ hj)).resolve_left (fun g => he (g ▸ hj))
  have hg : Quint.reps n (insert i X) ⊆ Quint.reps n X :=
    fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,hh hj,hh ((reflected _ _ j hj).2)⟩
  have hr := card_le_card hg
  rw [Quint.reps_card,Quint.reps_card] at hr
  rw [r,r,le_antisymm hr (rmono (subset_insert _ _) n)]

lemma signed_cover (h : signed X ≠ 0) : cover X := by
  intro i hi
  by_contra hh
  apply h
  rw [signed,← insert_erase hi,sum_powerset_insert (notMem_erase i X),← sum_add_distrib]
  refine sum_eq_zero fun Y hy => ?_
  have he := mem_powerset.mp hy
  have hg : i ∉ Y := fun g => (mem_erase.mp (he g)).1 rfl
  have hu : insert i Y ⊆ X := insert_subset hi (he.trans (erase_subset _ _))
  have hn : ¬∃ U ⊆ insert i Y, i ∈ U ∧ 8 ≤ U.card ∧ Quint.Mirror U :=
    fun ⟨U,hU,g⟩ => hh ⟨U,hU.trans hu,g⟩
  rw [unchanged_away hn,card_insert_of_notMem hg,← add_assoc,pow_succ]
  ring

lemma signed_bound (hx : X.card ≤ 10) : |signed X| ≤ 1024 := by
  apply (Quint.ceiling (X := X) (f := fun Y => (-1:ℝ)^(X.card+Y.card)*mass Y)
    (M := 1) (fun Y => ?_)).trans
  · rw [mul_one]
    exact_mod_cast (show 2^X.card ≤ (1024:ℕ) from Nat.pow_le_pow_right (by decide) hx)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (mass_bounds _).1]
  exact (mass_bounds _).2

end Erdos749.Moment.Mosaic
