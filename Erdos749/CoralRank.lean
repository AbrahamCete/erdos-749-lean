import Erdos749.OrchardFields
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Matroid.Rank.ENat

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

/-- The non-principal scale filter. Its ground field is fixed; only the subfields vary. -/
abbrev W := (hyperfilter ℕ : Filter ℕ)
abbrev F := Orchard.Sky 3
abbrev S := Germ W F

def lift : (ℕ → F) →+* S := Germ.coeRingHom W

instance : CharP S 3 :=
  CharP.of_ringHom_of_ne_zero (lift.comp (Pi.constRingHom ℕ F)) 3 (by decide)

instance : Algebra (ZMod 3) S := ZMod.algebra _ _

def sky : Matroid S := AlgebraicIndependent.matroid (ZMod 3) S

lemma ground : sky.E = Set.univ := rfl

lemma count_mv {ι : Type} [Countable ι] : Countable (MvPolynomial ι (ZMod 3)) := by
  change Countable (AddMonoidAlgebra (ZMod 3) (ι →₀ ℕ))
  exact AddMonoidAlgebra.coeff_injective.countable

lemma count_poly (R : Type) [CommRing R] [Countable R] : Countable (Polynomial R) := by
  let : Countable (AddMonoidAlgebra R ℕ) := AddMonoidAlgebra.coeff_injective.countable
  exact Polynomial.toFinsupp_injective.countable

lemma small (T : Finset S) : (sky.closure T).Countable := by
  unfold sky
  rw [AlgebraicIndependent.matroid_closure_eq]
  let R := Algebra.adjoin (ZMod 3) (↑T : Set S)
  have hc : Countable R := by
    unfold R
    rw [Algebra.adjoin_eq_range]
    let : Countable (MvPolynomial (↑T : Type) (ZMod 3)) := count_mv
    exact Set.rangeFactorization_surjective.countable
  let := count_poly R
  apply Set.Countable.mono (s₂ := ⋃ p : Polynomial R,
    (↑(p.aroots S).toFinset : Set S))
  · intro x hx
    obtain ⟨p,hp,hx⟩ := (Subalgebra.mem_algebraicClosure R S).mp hx
    exact Set.mem_iUnion.mpr ⟨p, Multiset.mem_toFinset.mpr
      (Polynomial.mem_aroots.mpr ⟨hp,hx⟩)⟩
  · exact Set.countable_iUnion fun p => (Finset.finite_toSet _).countable

/-- A fixed power can lose a finite kernel, but no transcendence rank. -/
def Radical (L : Subfield S) :=
  ∀ {x : S} {k : ℕ}, 0 < k → x^k ∈ L → x ∈ L

def generated (T : Finset S) (x : S) :=
  ∀ L : Subfield S, Radical L → (∀ y ∈ T, y ∈ L) → x ∈ L

lemma generated.dep {T : Finset S} {x : S} (h : generated T x) : x ∈ sky.closure T := by
  unfold sky
  rw [AlgebraicIndependent.matroid_closure_eq]
  let R := Algebra.adjoin (ZMod 3) (↑T : Set S)
  let A := Subalgebra.algebraicClosure R S
  let L : Subfield S := { A.toSubring with
    inv_mem' := fun {y} hy => (Subalgebra.mem_algebraicClosure R S).mpr
      ((Subalgebra.mem_algebraicClosure R S).mp hy).inv }
  apply h L
  · intro y n hn hy
    exact (Subalgebra.mem_algebraicClosure R S).mpr
      (IsAlgebraic.of_pow hn ((Subalgebra.mem_algebraicClosure R S).mp hy))
  intro y hy
  exact (Subalgebra.mem_algebraicClosure R S).mpr (isAlgebraic_algebraMap
    (⟨y, Algebra.subset_adjoin hy⟩ : R))

theorem credit {U T : Finset S} (hu : sky.Indep U)
    (ht : ∀ x ∈ U, generated T x) : U.card ≤ T.card := by
  have hh : (↑U : Set S).encard ≤ (↑T : Set S).encard :=
    calc
      _ ≤ sky.eRk (sky.closure T) := hu.encard_le_eRk_of_subset
        (fun x hx => (ht x hx).dep)
      _ = sky.eRk T := sky.eRk_closure_eq _
      _ ≤ _ := sky.eRk_le_encard _
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at hh
  exact_mod_cast hh

lemma rank_insert {T : Finset S} {x : S} (h : sky.Indep T) (hx : x ∉ sky.closure T) :
    sky.Indep (↑(insert x T : Finset S) : Set S) ∧ x ∉ T := by
  rw [coe_insert]
  refine ⟨h.insert_indep_iff.mpr (.inl ⟨?_,hx⟩),
    fun he => hx (sky.subset_closure _ (by rw [ground]; exact Set.subset_univ _) he)⟩
  rw [ground]; trivial

/-- Select independent samples subject to pairwise restrictions with countable fibres. -/
theorem select {X : Set S} (hx : ¬ X.Countable)
    (rel : S → S → Prop) (hrel : ∀ a ∈ X, {x ∈ X | ¬rel a x}.Countable)
    (sym : ∀ a ∈ X, ∀ b ∈ X, rel a b → rel b a)
    {T : Finset S} (ht : sky.Indep T) (m : ℕ) :
    ∃ B : Finset S, ↑B ⊆ X ∧ B.card = m ∧ Disjoint T B ∧
      sky.Indep (↑(T ∪ B) : Set S) ∧ (↑B : Set S).Pairwise rel := by
  induction m with
  | zero => exact ⟨∅,by simp, rfl, by simp, by simpa, by simp⟩
  | succ m ih =>
    obtain ⟨B,hb,hc,hd,hi,hp⟩ := ih
    let bad := ⋃ a ∈ (↑B : Set S), {x ∈ X | ¬rel a x}
    have hs : bad.Countable := B.finite_toSet.countable.biUnion fun a ha => hrel a (hb ha)
    obtain ⟨x,hxX,hx⟩ : ∃ x ∈ X, x ∉ sky.closure (↑(T ∪ B) : Set S) ∪ bad := by
      by_contra! hh
      exact hx (((small _).union hs).mono fun x hx => hh x hx)
    have hgood (a : S) (ha : a ∈ B) : rel a x :=
      of_not_not fun h => hx (.inr (Set.mem_iUnion₂.mpr ⟨a,ha,hxX,h⟩))
    obtain ⟨hix,hn⟩ := rank_insert hi (fun h => hx (.inl h))
    rw [mem_union, not_or] at hn
    refine ⟨insert x B, ?_, by rw [card_insert_of_notMem hn.2,hc],
      disjoint_insert_right.mpr ⟨hn.1,hd⟩, by rwa [union_insert], ?_⟩
    · rw [coe_insert]; exact Set.insert_subset hxX hb
    · rw [coe_insert]
      rintro a (rfl|ha) b (rfl|hb') hab
      · exact (hab rfl).elim
      · exact sym _ (hb hb') _ hxX (hgood b hb')
      · exact hgood a ha
      · exact hp ha hb' hab

def Generic {ι : Type} [Fintype ι] (c : ι → S) :=
  Function.Injective c ∧ sky.Indep (↑(univ.image c) : Set S)

theorem fill {ι : Type} [Fintype ι] {X : Set S} (hx : ¬ X.Countable) :
    ∃ c : ι → S, Generic c ∧ ∀ i, c i ∈ X := by
  obtain ⟨B,hb,hc,-,hi,-⟩ := select hx (fun _ _ => True) (by simp)
    (by simp) (T := ∅) (by rw [coe_empty]; exact sky.empty_indep) (Fintype.card ι)
  rw [empty_union] at hi
  let e : ι ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hc])
  refine ⟨fun i => (e i).val, ⟨Subtype.val_injective.comp e.injective, hi.subset ?_⟩,
    fun i => hb (e i).property⟩
  intro x hx'
  obtain ⟨i,-,rfl⟩ := mem_image.mp hx'
  exact (e i).property

end Erdos749.Coral
