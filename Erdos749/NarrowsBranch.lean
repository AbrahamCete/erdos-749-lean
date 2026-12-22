import Erdos749.EstuarySchedule

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Shoal (feeBits cost Aperture)
abbrev Stripe (n : ℕ) := ∀ i, Finset (Word (grain n i))

abbrev Roll (n : ℕ) := (i : ↥(sites n)) → ↥(guide n (grain n i.val))

abbrev Columns (n : ℕ) := Roll n ⊕ Estuary.Wire n

/-- Keep the (large, dependent) product out of reductions of index types. -/
lemma copy_number (n : ℕ) : ∃ k : ℕ, Fintype.card (Columns n) = k := ⟨_,rfl⟩

def copies (n : ℕ) := (copy_number n).choose

lemma copies_eq (n : ℕ) : Fintype.card (Columns n) = copies n := (copy_number n).choose_spec

def pages (n : ℕ) : Columns n ≃ Fin (copies n) := Fintype.equivFinOfCardEq (copies_eq n)

abbrev Mark (n : ℕ) := Tags (copies n)

lemma copies_pos (n : ℕ) : 0 < copies n := by
  rw [← copies_eq]
  apply Fintype.card_pos_iff.mpr
  exact ⟨Sum.inl (fun i => Classical.choice (guide_exists n (grain n i.val)).to_subtype)⟩

lemma copies_le (h : Mature n) : copies n ≤ purse n := by
  rw [← copies_eq]
  unfold Columns Roll Estuary.Wire
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_pi]
  apply le_trans _ (Estuary.track_cost h)
  apply Nat.add_le_add_right
  apply le_trans (b:=∏ _i : ↥(sites n), 2^feeBits)
  · apply Finset.prod_le_prod
    intro i _
    rw [Fintype.card_coe,guide_eq h (grain_lb _ _)]
    exact ((shelf (grain n i.val) (opened h (grain_lb _ _))).ways _).trans cost
  rw [prod_const,card_univ,Fintype.card_coe,← pow_mul,mul_comm feeBits]
  rw [Estuary.track,Estuary.quota,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by
    have := Nat.mul_le_mul_left (sites n).card (by decide : feeBits ≤ Estuary.tax)
    unfold Estuary.mass;omega)

lemma copies_few (h : Mature n) : copies n ≤ purse n^3 :=
  (copies_le h).trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (purse_pos n) (by decide)))

lemma copies_n (h : Mature n) : copies n ≤ n :=
  (copies_le h).trans (((pow_one _).symm.le.trans
    (Nat.pow_le_pow_right (purse_pos n) (by decide))).trans h.saved)

def ribbon (n : ℕ) (u : Mark n) : Stripe n :=
  match (pages n).symm u.2 with
  | .inl r => fun i => if hi : i ∈ sites n then (r ⟨i,hi⟩).val else ∅
  | .inr t => Estuary.film n u.1 t

def spare (n : ℕ) (c : Bool) (t : Estuary.Wire n) : Mark n :=
  (c,pages n (.inr t))

lemma spare_eq (c : Bool) (t : Estuary.Wire n) :
    ribbon n (spare n c t) = Estuary.film n c t := by
  simp [spare,ribbon]

def Based (n w : ℕ) (U : Finset (Word w)) :=
  ∃ V ∈ guide n w, ∃ e, ∀ x ∈ U, x-e ∈ V

lemma ribbon_mem (h : Mature n) (u : Mark n) (hi : i ∈ sites n) :
    Based n (grain n i) (ribbon n u i) := by
  unfold ribbon
  cases (pages n).symm u.2 with
  | inl r =>
    refine ⟨_,(r ⟨i,hi⟩).property,0,?_⟩
    simp [hi]
  | inr t =>
    obtain ⟨S,hS,he⟩ := Estuary.arm_guide h i
    refine ⟨S,hS,Estuary.phase n u.1 t ⟨i,hi⟩,?_⟩
    intro x hx
    simp only [Estuary.film,dite_eq_left hi] at hx
    exact he _ (Harbor.mem_slide.mp hx)

lemma ribbon_size (h : Mature n) (u : Mark n) (i : ℕ) : (ribbon n u i).card ≤ 2^grain n i := by
  by_cases hi : i ∈ sites n
  · obtain ⟨V,hV,e,he⟩ := ribbon_mem h u hi
    rw [guide_eq h (grain_lb _ _)] at hV
    apply le_trans _ ((shelf (grain n i) (opened h (grain_lb _ _))).small _ _ hV)
    exact card_le_card_of_injOn (· - e) he (fun _ _ _ _ h => sub_left_inj.mp h)
  unfold ribbon
  cases (pages n).symm u.2 <;> simp [Estuary.film,hi]

lemma ribbon_exists (S : Stripe n) (hs : ∀ i ∈ sites n, S i ∈ guide n (grain n i)) :
    ∃ u : Mark n, ∀ i ∈ sites n, ribbon n u i = S i := by
  let v : Roll n := fun i => ⟨S i.val,hs i.val i.property⟩
  refine ⟨(false,pages n (.inl v)),fun i hi => ?_⟩
  simp only [ribbon,dite_eq_left hi,Equiv.symm_apply_apply,v]

lemma ribbon_open (h : Mature n) (u : Mark n) (hi : i ∈ sites n) :
    Aperture (ribbon n u i) := by
  unfold ribbon
  cases (pages n).symm u.2 with
  | inl r =>
    have hh := (r ⟨i,hi⟩).property
    simp only [guide_eq h (grain_lb n i)] at hh
    simp only [dite_eq_left hi]
    exact (shelf (grain n i) (opened h (grain_lb _ _))).aperture _ _ hh
  | inr t =>
    simp only [Estuary.film,dite_eq_left hi]
    exact Estuary.arm_open h _ _ _

lemma guide_basis (h : Mature n) (i : ℕ) (z : Word (grain n i)) :
    ∃ U ∈ guide n (grain n i), ∃ V ∈ guide n (grain n i), ∃ x ∈ U, ∃ y ∈ V, x+y=z := by
  rw [guide_eq h (grain_lb ..)]
  exact (shelf _ (opened h (grain_lb ..))).basis _ _

end Erdos749.Narrows
