import Erdos749.FibreCubes

/-! Exact product-measure costs of forcing bits on or off. -/

open Finset
noncomputable section
namespace Erdos749.Moment

lemma prod_mono {s : Finset ℕ} {a b : ℕ → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hab : ∀ i ∈ s, a i ≤ b i) : ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx,prod_insert hx]
    have hs : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
    exact mul_le_mul (hab _ (mem_insert_self _ _))
      (ih hs fun i hi => hab i (mem_insert_of_mem hi)) (prod_nonneg hs)
      ((ha _ (mem_insert_self _ _)).trans (hab _ (mem_insert_self _ _)))

lemma ends_prod {n : ℕ} {U : Finset ℕ} (h : U ⊆ slots n) (p : ℕ → ℝ) :
    ∏ i ∈ ends n U, p i = ∏ i ∈ U, (p i * p (n-i)) := by
  have inj : Set.InjOn (n - ·) (↑U : Set ℕ) := by
    intro i hi j hj he
    have := (slot _ _).mp (h hi)
    have := (slot _ _).mp (h hj)
    change n-i = n-j at he
    omega
  have hd : Disjoint U (U.image (n - ·)) := by
    rw [Finset.disjoint_left]
    intro i hi he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    have := (slot _ _).mp (h hi)
    have := (slot _ _).mp (h hj)
    omega
  rw [ends,prod_union hd,prod_image inj,prod_mul_distrib]

namespace Coin
variable (b : Coin) {S T : Finset ℕ}

lemma nonneg {f : Finset ℕ → ℝ} (h : ∀ F, 0 ≤ f F) : 0 ≤ b.E S f :=
  sum_nonneg fun F _ => mul_nonneg (b.wt_pos _ _) (h F)

lemma on_factor (h : T ⊆ S) (f : Finset ℕ → ℝ) (hf : ∀ i ∈ T, ∀ F, f (insert i F) = f F) :
    b.E S (fun F => if T ⊆ F then f F else 0) = (∏ i ∈ T, b.p i) * b.E S f := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have he (F : Finset ℕ) : T ⊆ insert i F ↔ T ⊆ F := by grind
    simp only [insert_subset_iff,ite_and]
    rw [b.factor (h (mem_insert_self _ _)) _ (by
      intro F; simp only [he F, hf i (mem_insert_self _ _) F]),
      prod_insert hi,mul_assoc,ih (by grind) (by grind)]

lemma force (h : T ⊆ S) (f : Finset ℕ → ℝ) :
    b.E S (fun F => if T ⊆ F then f F else 0) =
      (∏ i ∈ T, b.p i) * b.E S (fun F => f (F ∪ T)) := by
  rw [← b.on_factor h _ (by
    intro i hi F
    rw [show insert i F ∪ T = F ∪ T by ext a; simp; grind])]
  congr 1
  funext F
  split
  · next ht => rw [union_eq_left.mpr ht]
  · rfl

lemma on_prob (h : T ⊆ S) :
    b.E S (fun F => if T ⊆ F then 1 else 0) = ∏ i ∈ T, b.p i := by
  rw [b.on_factor h _ (by simp),b.const,mul_one]

lemma absent {x : ℕ} (hx : x ∈ S) (f : Finset ℕ → ℝ)
    (hf : ∀ F, f (insert x F) = f F) :
    b.E S (fun F => if x ∉ F then f F else 0) = (1-b.p x) * b.E S f := by
  have he (F : Finset ℕ) : (if x ∉ F then f F else 0) + (if x ∈ F then f F else 0) = f F := by
    split <;> simp_all
  have hh := b.add S (fun F => if x ∉ F then f F else 0) (fun F => if x ∈ F then f F else 0)
  rw [funext he, b.factor hx _ hf] at hh
  linarith

lemma off_factor (h : T ⊆ S) (f : Finset ℕ → ℝ) (hf : ∀ i ∈ T, ∀ F, f (insert i F) = f F) :
    b.E S (fun F => if Disjoint T F then f F else 0) =
      (∏ i ∈ T, (1-b.p i)) * b.E S f := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have he (F : Finset ℕ) : Disjoint T (insert i F) ↔ Disjoint T F := by simp [hi]
    simp only [disjoint_insert_left,ite_and]
    rw [b.absent (h (mem_insert_self _ _)) _ (by
      intro F; simp only [he F, hf i (mem_insert_self _ _) F]),
      prod_insert hi,mul_assoc,ih (by grind) (by grind)]

lemma force_off (h : T ⊆ S) (f : Finset ℕ → ℝ) :
    b.E S (fun F => if Disjoint T F then f F else 0) =
      (∏ i ∈ T, (1-b.p i)) * b.E S (fun F => f (F \ T)) := by
  rw [← b.off_factor h _ (by
    intro i hi F
    rw [show insert i F \ T = F \ T by ext a; simp; grind])]
  congr 1
  funext F
  split
  · next ht => rw [sdiff_eq_self_of_disjoint ht.symm]
  · rfl

lemma prob_pos (n i) : 0 ≤ b.prob n i := mul_nonneg (b.pos _) (b.pos _)

lemma prob_le (n i) : b.prob n i ≤ 1 :=
  (mul_le_of_le_one_left (b.pos _) (b.bound _)).trans (b.bound _)

def cost (n : ℕ) (U : Finset ℕ) := ∏ i ∈ U, b.prob n i

lemma cost_pos (n U) : 0 ≤ b.cost n U := prod_nonneg fun _ _ => b.prob_pos _ _

lemma drop_cost {n N : ℕ} (hn : n < N) {U : Finset ℕ} (hu : U ⊆ slots n)
    (hs : ∀ i ∈ U, b.p i ≤ 1/3 ∧ b.p (n-i) ≤ 1/4)
    {f : Finset ℕ → ℝ} (hf : ∀ F, 0 ≤ f F) :
    b.E (range N) (fun F => if U ⊆ hits n F then f (F \ ends n U) else 0) ≤
      2^U.card * b.cost n U * b.E (range N) f := by
  have ht := ends_range hn hu
  simp only [← ends_sub hu]
  rw [b.force ht]
  simp only [union_sdiff_right]
  have he : b.E (range N) (fun F => if Disjoint (ends n U) F then f F else 0) ≤
      b.E (range N) f := b.mono _ fun F => by split; exact le_rfl; exact hf F
  rw [b.force_off ht] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (mul_nonneg (by positivity) (b.cost_pos n U)))
  rw [← mul_assoc, ends_prod hu, ends_prod hu, cost, ← Finset.prod_const, ← prod_mul_distrib,
    ← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (b.nonneg fun _ => hf _)
  apply prod_mono (fun _ _ => b.prob_pos _ _)
  intro i hi
  have hh := mul_le_mul (show (2:ℝ)/3 ≤ 1-b.p i by linarith [(hs i hi).1])
    (show (3:ℝ)/4 ≤ 1-b.p (n-i) by linarith [(hs i hi).2]) (by norm_num)
    (sub_nonneg.mpr (b.bound _))
  unfold prob
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (b.pos i) (b.pos (n-i)))]

end Coin
end Erdos749.Moment
