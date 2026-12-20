import Erdos749.LocalizeRow

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! The Fourier coefficients of a cubic in independent centred bits.
Forcing a coordinate to one is a two-term update of the coefficients. -/

variable {a : Coin} {X Y S T U : V} {i j : ℕ}

def cubic (S : V) (c : M) := ∑ X ∈ three S, c X • Marked.test X
def block (S : V) (c : M) (K : V → V → ℝ) :=
  ∑ X ∈ three S, ∑ Y ∈ three S, c X * c Y * K X Y

def proj (a : Coin) (S : V) (c : M) (T U : V) :=
  ∑ X ∈ three S, c X * coord a (S \ T) (X \ T) U

def unitCost (a : Coin) (b : M) (U : V) := variance a U * b U ^ 2

def totalCost (a : Coin) (S : V) (b : M) := ∑ U ∈ three S, unitCost a b U

lemma unit_pos (a : Coin) (b U) : 0 ≤ unitCost a b U :=
  mul_nonneg (variance_pos _ _) (sq_nonneg _)

lemma total_pos (a : Coin) (S b) : 0 ≤ totalCost a S b :=
  sum_nonneg fun _ _ => unit_pos _ _ _

lemma coord_zero (a : Coin) (S : V) (h : X.card < U.card) : coord a S X U = 0 := by
  obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬U ⊆ X from fun h' => h.not_ge (card_le_card h'))
  rw [coord,prod_eq_zero hi (by simp [bit,hn]),zero_mul]

lemma proj_zero (a : Coin) (S : V) (c : M) (T : V) (h : 3 < U.card) :
    proj a S c T U = 0 := by
  refine sum_eq_zero fun X hx => ?_
  have hh := (card_le_card (sdiff_subset (s := X) (t := T))).trans (in_three.mp hx).2
  rw [coord_zero a _ (hh.trans_lt h),mul_zero]

lemma proj_top (a : Coin) (S : V) (c : M) (hu : U ∈ three S) (hc : U.card = 3) :
    proj a S c ∅ U = c U := by
  unfold proj
  simp only [sdiff_empty]
  rw [sum_eq_single_of_mem U hu]
  · have hb : ∏ i ∈ U, bit U i = 1 := prod_eq_one fun _ hi => by simp [bit,hi]
    have hs : ∏ i ∈ S \ U, base a U i = 1 :=
      prod_eq_one fun _ hi => by simp [base,(mem_sdiff.mp hi).2]
    simp only [coord,hb,hs,mul_one]
  · intro X hx hn
    have hh : ¬U ⊆ X := fun hs =>
      hn (eq_of_subset_of_card_le hs ((in_three.mp hx).2.trans_eq hc.symm)).symm
    obtain ⟨i,hi,ho⟩ := not_subset.mp hh
    rw [coord,prod_eq_zero hi (by simp [bit,ho]),zero_mul,mul_zero]

lemma coord_step (a : Coin) (X : V) (hi : i ∈ S) (hu : i ∉ U) :
    coord a (S.erase i) (X.erase i) U =
      coord a S X U + (1-a.p i) * coord a S X (insert i U) := by
  have he : S.erase i \ U = S \ insert i U := by ext; simp; tauto
  have h1 : (∏ j ∈ U, bit (X.erase i) j) = ∏ j ∈ U, bit X j := by
    refine prod_congr rfl fun j hj => ?_
    have hn : j ≠ i := by rintro rfl; contradiction
    simp [bit,hn]
  have h2 : (∏ j ∈ S \ insert i U, base a (X.erase i) j) =
      ∏ j ∈ S \ insert i U, base a X j := by
    refine prod_congr rfl fun j hj => ?_
    have hn : j ≠ i := fun he => (mem_sdiff.mp hj).2 (by simp [he])
    simp [base,hn]
  have h3 : S \ U = insert i (S \ insert i U) := by ext; simp; grind
  unfold coord
  rw [he,h1,h2,h3,prod_insert (by simp),prod_insert hu]
  by_cases hh : i ∈ X <;> simp only [show base a X i =
    (if i ∈ X then a.p i else 1) from rfl,show bit X i = (if i ∈ X then 1 else 0) from rfl,
    hh,ite_true,ite_false] <;> ring

lemma proj_step (a : Coin) (c : M) (hi : i ∈ S \ T) (hu : i ∉ U) :
    proj a S c (insert i T) U = proj a S c T U + (1-a.p i) * proj a S c T (insert i U) := by
  have he (X : V) : X \ insert i T = (X \ T).erase i := by ext; simp; tauto
  unfold proj
  rw [Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun X _ => by rw [he,he,coord_step _ _ hi hu]; ring

lemma proj_pair (a : Coin) (c : M) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hu : i ∉ U) (hv : j ∉ U) :
    let b := proj a S c ∅
    proj a S c {i,j} U = b U + (1-a.p i)*(1-a.p j)*b (U ∪ {i,j}) +
      ((1-a.p i)*b (insert i U) + (1-a.p j)*b (insert j U)) := by
  have he : insert j (insert i U) = U ∪ {i,j} := by ext; simp; tauto
  dsimp only
  rw [proj_step a c (mem_sdiff.mpr ⟨hi,by simp [hne]⟩) hu]
  have h0 : j ∈ S \ ∅ := by simpa
  rw [← insert_empty_eq j,proj_step a c h0 hv,proj_step a c h0 (by simp [hv,hne.symm]),he,insert_empty_eq]
  ring

end Erdos749.Moment.Localize
