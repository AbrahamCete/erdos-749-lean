import Erdos749.LocalizeBase

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! In centred coordinates the two complete endpoints move degree by
two, whereas each one-endpoint error is paid by a small marginal. -/

variable {a : Coin} {X Y S T U : V} {i j : ℕ} {δ : ℝ}

def high (δ : ℝ) (U : V) := if U.card ≤ 1 then 2*(1+δ) else 1+δ
def low (δ : ℝ) (U : V) := if U.card ≤ 1 then (1-δ)/2 else 1-δ

lemma scalar (A B C D : ℝ) (hp : 0 < δ) (hd : δ ≤ 1)
    (hb : 1 < U.card → B=0) :
    low δ U*A^2 - B^2 - 4/δ*(C^2+D^2) ≤ (A+B+(C+D))^2 ∧
    (A+B+(C+D))^2 ≤ high δ U*A^2 + 2*(1+δ)*B^2 + 4/δ*(C^2+D^2) := by
  have he : (1-δ)*(A+B)^2 - 4/δ*(C^2+D^2) ≤ (A+B+(C+D))^2 ∧
      (A+B+(C+D))^2 ≤ (1+δ)*(A+B)^2 + 4/δ*(C^2+D^2) := by
    constructor
    · apply le_of_mul_le_mul_left _ hp
      field_simp
      linarith only [sq_nonneg (δ*(A+B)+(C+D)),sq_nonneg (C-D),sq_nonneg C,sq_nonneg D,
        mul_nonneg hp.le (sq_nonneg (C+D))]
    · apply le_of_mul_le_mul_left _ hp
      field_simp
      linarith only [sq_nonneg (δ*(A+B)-(C+D)),sq_nonneg (C-D),
        mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (C+D))]
  have hh : 0 ≤ 1+δ := by linarith
  constructor
  · refine le_trans (sub_le_sub ?_ le_rfl) he.1
    unfold low
    split
    · linarith only [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (A+2*B)),
        mul_nonneg hp.le (sq_nonneg B)]
    · next hu => rw [hb (by omega)]; simp
  · refine he.2.trans (add_le_add_left ?_ _)
    unfold high
    split
    · linarith only [mul_nonneg hh (sq_nonneg (A-B))]
    · next hu => rw [hb (by omega)]; simp

lemma var_insert (a : Coin) (hi : i ∉ U) :
    variance a (insert i U) = a.p i*(1-a.p i)*variance a U := by
  rw [variance,variance,wt,wt,blank,blank,prod_insert hi,prod_insert hi]
  ring

lemma var_weak (a : Coin) (hi : i ∉ U) (x : ℝ) :
    a.p i * variance a U * ((1-a.p i)*x)^2 ≤ variance a (insert i U) * x^2 := by
  rw [show a.p i * variance a U * ((1-a.p i)*x)^2 =
      (1-a.p i)*(variance a (insert i U)*x^2) by rw [var_insert _ hi]; ring]
  exact mul_le_of_le_one_left (mul_nonneg (variance_pos _ _) (sq_nonneg _))
    (sub_le_self _ (a.pos _))

lemma var_single (ha : ∀ i, a.p i ≤ δ^2) (hi : i ∉ U) (j : ℕ) (b : M) :
    a.p i * a.p j * variance a U * ((1-a.p i)*b (insert i U))^2 ≤
      δ^2 * unitCost a b (insert i U) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha j) (unit_pos a b _))
  unfold unitCost
  linarith only [mul_le_mul_of_nonneg_left (var_weak a hi (b (insert i U))) (a.pos j)]

lemma var_both (a : Coin) (hi : i ∉ U) (hj : j ∉ U) (hne : i ≠ j) (b : M) :
    a.p i * a.p j * variance a U *
        ((1-a.p i)*(1-a.p j)*b (U ∪ {i,j}))^2 ≤ unitCost a b (U ∪ {i,j}) := by
  let x := b (U ∪ {i,j})
  have h1 := mul_le_mul_of_nonneg_left (var_weak a hi ((1-a.p j)*x)) (a.pos j)
  have h2 := var_weak a (show j ∉ insert i U by simp [hne.symm,hj]) x
  rw [show insert j (insert i U) = U ∪ {i,j} by ext; simp; tauto] at h2
  unfold unitCost
  unfold x at h1 h2
  linarith only [h1,h2]


def singleCost (a : Coin) (b : M) (i j : ℕ) (U : V) :=
  unitCost a b (insert i U) + unitCost a b (insert j U)

lemma insert_cost (c : M) (ha : ∀ i, a.p i ≤ δ^2) (hp : 0 < δ) (hd : δ ≤ 1)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (hu : i ∉ U) (hv : j ∉ U) :
    let b := proj a S c ∅
    let x := a.p i * a.p j * unitCost a (proj a S c {i,j}) U
    let y := a.p i * a.p j * unitCost a b U
    let z := unitCost a b (U ∪ {i,j})
    let t := 4*δ * singleCost a b i j U
    low δ U * y - z - t ≤ x ∧ x ≤ high δ U * y + 2*(1+δ)*z + t := by
  let b := proj a S c ∅
  let A := b U
  let B := (1-a.p i)*(1-a.p j)*b (U ∪ {i,j})
  let C := (1-a.p i)*b (insert i U)
  let D := (1-a.p j)*b (insert j U)
  let r := a.p i * a.p j * variance a U
  have hn : 0 ≤ r := mul_nonneg (mul_nonneg (a.pos i) (a.pos j)) (variance_pos _ _)
  have he : a.p i * a.p j * unitCost a (proj a S c {i,j}) U =
      r * (A+B+(C+D))^2 := by rw [unitCost,proj_pair a c hi hj hne hu hv]; exact (mul_assoc _ _ _).symm
  have hB (h : 1 < U.card) : B = 0 := by
    have hu' : Disjoint U ({i,j} : V) := by simp [hu,hv]
    have hc : 3 < (U ∪ {i,j}).card := by
      rw [card_union_of_disjoint hu']
      simp [hne]
      omega
    unfold B b
    rw [proj_zero a S c ∅ hc,mul_zero]
  have hb : r * B^2 ≤ unitCost a b (U ∪ {i,j}) := var_both a hu hv hne b
  have hC : r*C^2 ≤ δ^2 * unitCost a b (insert i U) := var_single ha hu j b
  have hD : r*D^2 ≤ δ^2 * unitCost a b (insert j U) := by
    unfold r D
    rw [mul_comm (a.p i)]
    exact var_single ha hv i b
  have ht : r * (4/δ * (C^2+D^2)) ≤ 4*δ * singleCost a b i j U := by
    unfold singleCost
    field_simp
    linarith only [hC,hD]
  obtain ⟨hl,hh⟩ := scalar A B C D hp hd hB
  have hy : a.p i * a.p j * unitCost a b U = r*A^2 := (mul_assoc _ _ _).symm
  dsimp only
  rw [he,hy]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hn,hb,ht]
  · linarith only [mul_le_mul_of_nonneg_left hh hn,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+δ by linarith),ht]

end Erdos749.Moment.Localize
