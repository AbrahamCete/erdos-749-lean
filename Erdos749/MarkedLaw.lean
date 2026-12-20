import Erdos749.CubicThreshold

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! The marked relaxation records which strict edges fire. In contrast
to scalar factorial moments, these equations can price conditioning on
two specified, very unlikely edges. -/

abbrev Weights := Finset ℕ → ℝ

def test (U S : Finset ℕ) : ℝ := if U ⊆ S then 1 else 0

structure Law (a : Coin) (g n : ℕ) (w : Weights) : Prop where
  pos : ∀ S ⊆ slots n, 0 ≤ w S
  cap : ∀ S ⊆ slots n, g < S.card → w S = 0
  match3 : ∀ U ⊆ slots n, U.card ≤ 3 →
    ∑ S ∈ (slots n).powerset, w S * test U S = a.cost n U

def elem (q : Seq) (B : Finset ℕ) (j : ℕ) : ℝ :=
  ∑ U ∈ powersetCard j B, ∏ i ∈ U, q i

lemma fall_eq {B S : Finset ℕ} (h : S ⊆ B) (j : ℕ) :
    fall j S.card = (j.factorial:ℝ) * ∑ U ∈ powersetCard j B, test U S := by
  have he : (powersetCard j B).filter (· ⊆ S) = powersetCard j S := by
    ext U
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun hh => ⟨⟨hh.1.trans h,hh.2⟩,hh.1⟩⟩
  simp only [test,sum_boole,he,card_powersetCard,fall,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]

lemma elem_eq (a : Coin) (n j : ℕ) :
    Cubic.moment a j n = (j.factorial:ℝ) * elem (a.prob n) (slots n) j := by
  unfold Cubic.moment Coin.fac count
  conv_lhs => arg 3; ext F; rw [fall_eq (B := slots n) (S := hits n F) (filter_subset _ _)]
  rw [Coin.scale,Coin.sum,elem]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have h := (mem_powersetCard.mp hU).1
  simp only [test,← ends_sub h]
  rw [Coin.on_prob a (ends_range (Nat.lt_succ_self n) h),ends_prod h]
  rfl

variable {a : Coin} {n g i j : ℕ} {w : Weights}

lemma Law.norm (h : Law a g n w) : ∑ S ∈ (slots n).powerset, w S = 1 := by
  simpa [test,Coin.cost] using h.match3 ∅ (empty_subset _) (by simp)

lemma Law.mean (h : Law a g n w) (hj : j ≤ 3) :
    ∑ S ∈ (slots n).powerset, w S * fall j S.card = Cubic.moment a j n := by
  rw [elem_eq,elem]
  calc
    _ = ∑ S ∈ (slots n).powerset, ∑ U ∈ powersetCard j (slots n),
          (j.factorial:ℝ) * (w S * test U S) := by
        refine sum_congr rfl fun S hS => ?_
        rw [fall_eq (mem_powerset.mp hS),← Finset.mul_sum,← Finset.mul_sum]
        ring
    _ = _ := by
        rw [sum_comm,Finset.mul_sum]
        refine sum_congr rfl fun U hU => ?_
        obtain ⟨hs,he⟩ := mem_powersetCard.mp hU
        rw [← Finset.mul_sum,h.match3 _ hs (he ▸ hj)]
        rfl

lemma Law.empty (h : Law a g n w) : 0 ≤ w ∅ ∧ w ∅ ≤ 1 := by
  refine ⟨h.pos _ (empty_subset _),?_⟩
  exact (single_le_sum (f := w) (fun S hS => h.pos _ (mem_powerset.mp hS))
    (mem_powerset.mpr (empty_subset _))).trans_eq h.norm

lemma atom (n : ℕ) (w : Weights) : ∑ S ∈ (slots n).powerset,
    w S * (if S.card = 0 then 1 else 0) = w ∅ := by
  simp [mul_ite]

lemma marked_pair (h : Law a 4 n w) {U : Finset ℕ}
    (hu : U ⊆ slots n) (h2 : U.card = 2) (hp : 0 < a.cost n U) :
    ∑ i ∈ slots n \ U, a.prob n i ≤ 2 := by
  apply le_of_mul_le_mul_left _ hp
  rw [Finset.mul_sum]
  have hi (i) (hi : i ∈ slots n \ U) : a.cost n U * a.prob n i =
      ∑ S ∈ (slots n).powerset, w S * test (insert i U) S := by
    obtain ⟨his,hio⟩ := mem_sdiff.mp hi
    rw [h.match3 _ (insert_subset his hu) (by rw [card_insert_of_notMem hio,h2]),
      Coin.cost,Coin.cost,prod_insert hio,mul_comm]
  rw [sum_congr rfl hi,sum_comm,← h.match3 U hu (by omega),Finset.sum_mul]
  refine sum_le_sum fun S hS => ?_
  have hs := mem_powerset.mp hS
  rw [← Finset.mul_sum,mul_assoc]
  by_cases hh : 4 < S.card
  · simp [h.cap _ hs hh]
  refine mul_le_mul_of_nonneg_left ?_ (h.pos _ hs)
  by_cases hx : U ⊆ S
  · have he : ((slots n \ U).filter fun i => i ∈ S) = S \ U := by
      ext i
      rw [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
    simp only [test,insert_subset_iff,hx,and_true,ite_true,sum_boole,he,
      card_sdiff_of_subset hx,one_mul]
    exact_mod_cast (show S.card - U.card ≤ 2 by omega)
  · simp [test,insert_subset_iff,hx]

lemma marked_bound (h : Law a 4 n w) (hi : i ∈ slots n) (hj : j ∈ slots n)
    (hne : i ≠ j) (hpi : 0 < a.prob n i) (hpj : 0 < a.prob n j) :
    a.total n - 2 ≤ a.prob n i + a.prob n j := by
  have hs : ({i,j} : Finset ℕ) ⊆ slots n := insert_subset hi (singleton_subset_iff.mpr hj)
  have hc := marked_pair h hs (by simp [hne]) (by simpa [Coin.cost,hne] using mul_pos hpi hpj)
  rw [sum_sdiff_eq_sub hs] at hc
  simp only [sum_insert (show i ∉ ({j} : Finset ℕ) by simp [hne]),sum_singleton] at hc
  unfold Coin.total
  linarith only [hc]

end Erdos749.Moment.Marked
