import Erdos749.LocalizeMain
import Erdos749.LocalizeGram

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! The two localizing matrices for the strict count have an explicit
uniform price. Estimates act on *every* cubic in the vertex bits,
not merely polynomials in the count. -/

variable {a : Coin} {X Y S T U B : V} {n i : ℕ} {δ : ℝ}

def active (n : ℕ) (B : V) := ∑ i ∈ B, Marked.test (duo n i)

def full (a : Coin) (n : ℕ) (S B : V) (c : M) :=
  ∑ i ∈ B, a.prob n i * totalCost a (S \ duo n i) (proj a S c (duo n i))

def skew (a : Coin) (n : ℕ) (S B : V) (c : M) :=
  ∑ i ∈ B, block S c (link a (duo n i))

lemma Frame.expand (h : Frame n S B) (a : Coin) (c : M) :
    Octa.E a S (cubic S c ^ 2 * active n B) = full a n S B c - skew a n S B c := by
  rw [active,Finset.mul_sum,map_sum,full,skew,← sum_sub_distrib]
  exact sum_congr rfl fun _ hi => by rw [split a c (h.leg _ hi) (h.size hi),h.wt hi]

structure Fits (a : Coin) (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/512
  tiny : ∀ i, a.p i ≤ δ^2
  total : ∀ n, a.total n ≤ 2-64*δ

lemma Fits.mass (ha : Fits a δ) : ∀ n, a.total n ≤ 2 :=
  fun n => (ha.total n).trans (by linarith only [ha.pos])

lemma Frame.error (h : Frame n S B) (ha : Fits a δ) (c : M) :
    |skew a n S B c| ≤ δ * totalCost a S (proj a S c ∅) := by
  have hp := ha.pos
  have hs := ha.small
  have ht := total_pos a S (proj a S c ∅)
  have he (i) (hi : i ∈ B) :
      |block S c (link a (duo n i))| ≤
      75 * δ^2 * a.prob n i * totalCost a S (proj a S c ∅) := by
    rw [← h.wt hi]
    exact bill c S (h.size hi) ha.tiny ha.mass (by nlinarith)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  rw [← Finset.sum_mul,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ ht
  have hu : ∑ i ∈ B, a.prob n i ≤ 2 := (sum_le_sum_of_subset_of_nonneg h.sub
    (fun _ _ _ => a.prob_pos _ _)).trans (ha.mass n)
  nlinarith only [hp, mul_le_mul_of_nonneg_left hu (sq_nonneg δ),
    mul_le_mul_of_nonneg_left hs hp.le]

lemma Frame.budget {τ : ℝ} (h : Frame n S B) (ha : Fits a δ) (c : M)
    (hτ : 0 ≤ τ) (hh : a.total n ≤ 2-64*δ-τ) :
    let b := proj a S c ∅
    let t := totalCost a S b
    let cost := full a n S B c
    cost ≤ (4-26*δ-τ)*t ∧
      (2-128*δ ≤ ∑ i ∈ B, a.prob n i → (1-164*δ)*t ≤ cost) := by
  let b := proj a S c ∅
  let f := unitCost a b
  let t := totalCost a S b
  let l := fun i U => low δ U * (a.prob n i * f U)
  let u := fun i U => high δ U * (a.prob n i * f U)
  let o := fun i U => a.prob n i * unitCost a (proj a S c (duo n i)) U
  let z := fun i U => f (U ∪ duo n i)
  let w := fun i U => singleCost a b i (n-i) U
  have hb (i) (hi : i ∈ B) (U) (hu : U ∈ three (S \ duo n i)) :
      l i U - z i U - 4*δ * w i U ≤ o i U ∧
        o i U ≤ u i U + 2*(1+δ)*z i U + 4*δ * w i U := by
    have hs (j) (hj : j ∈ duo n i) : j ∉ U := fun h =>
      (mem_sdiff.mp ((in_three.mp hu).1 h)).2 hj
    exact insert_cost c ha.tiny ha.pos (ha.small.trans (by norm_num)) (h.left hi)
      (h.right hi) (h.neq hi) (hs i (by simp [duo])) (hs (n-i) (by simp [duo]))
  have h1 : pay n S B l - pay n S B z - 4*δ*pay n S B w ≤ pay n S B o := by
    simp only [pay,Finset.mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun i hi => sum_le_sum fun U hu => (hb i hi U hu).1
  have h2 : pay n S B o ≤ pay n S B u + 2*(1+δ)*pay n S B z + 4*δ*pay n S B w := by
    simp only [pay,Finset.mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i hi => sum_le_sum fun U hu => (hb i hi U hu).2
  have he : full a n S B c = pay n S B o := by simp only [full,totalCost,pay,o,Finset.mul_sum]
  have hz : pay n S B z ≤ pairBudget S f := h.pair_cost (unit_short _ _ _)
  have hw : pay n S B w ≤ 6*t := h.single_cost a c
  have hs := mul_le_mul_of_nonneg_left hw ha.pos.le
  dsimp only
  rw [he]
  change pay n S B o ≤ _ * t ∧ (_ → _ * t ≤ _)
  constructor
  · have hm : ∑ i ∈ B, a.prob n i ≤ 2-64*δ-τ := (sum_le_sum_of_subset_of_nonneg h.sub
      (fun _ _ _ => a.prob_pos _ _)).trans hh
    have hu : pay n S B u + 2*(1+δ) * pairBudget S f ≤ (4-50*δ-τ)*t :=
      highCost S ha.pos hτ hm (unit_short a S c)
    linarith only [hu,h2,hs,mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+δ by linarith [ha.pos])]
  · intro hm
    have hl : (1-140*δ)*t ≤ pay n S B l - pairBudget S f :=
      h.lowCost ha.tiny ha.pos ha.small hm (unit_short a S c)
    linarith only [hl,h1,hs,hz]

theorem Frame.operator {τ : ℝ} (h : Frame n S B) (ha : Fits a δ) (c : M)
    (hτ : 0 ≤ τ) (hh : a.total n ≤ 2-64*δ-τ) :
    let e := Octa.E a S (cubic S c ^ 2)
    let w := Octa.E a S (cubic S c ^ 2 * active n B)
    w ≤ (4-τ)*e ∧ (2-128*δ ≤ ∑ i ∈ B, a.prob n i → (1-165*δ)*e ≤ w) := by
  dsimp only
  rw [h.expand, norm]
  obtain ⟨hl,hu⟩ := h.budget ha c hτ hh
  obtain ⟨h1,h2⟩ := abs_le.mp (h.error ha c)
  constructor
  · linarith only [hl,h1,mul_nonneg ha.pos.le (total_pos a S (proj a S c ∅))]
  · exact fun hm => by linarith only [hu hm,h2]

end Erdos749.Moment.Localize
