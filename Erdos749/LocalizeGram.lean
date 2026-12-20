import Erdos749.LocalizeBase

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! The centred diagonal is exact through degree six. After forcing
a single two-vertex hit we have just one small correction. -/

variable {a : Coin} {X Y S T : V} {σ : ℝ}

lemma test_mul (X Y : V) : Marked.test X * Marked.test Y = Marked.test (X ∪ Y) := by
  ext F
  simp only [Pi.mul_apply,Marked.test,union_subset_iff]
  split_ifs <;> first | ring1 | tauto

lemma read_block (a : Coin) (c : M) (ht : T ⊆ S) :
    Octa.E a S (cubic S c ^ 2 * Marked.test T) =
      block S c (fun X Y => Octa.kernel a (X ∪ Y ∪ T)) := by
  rw [sq,cubic,Finset.sum_mul,Finset.sum_mul,map_sum]
  refine sum_congr rfl fun X hx => ?_
  rw [Finset.mul_sum,Finset.sum_mul,map_sum]
  refine sum_congr rfl fun Y hy => ?_
  have hu := union_subset (union_subset (in_three.mp hx).1 (in_three.mp hy).1) ht
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,test_mul,test_mul,
    map_smul,map_smul,read a hu]
  simp [mul_assoc]

lemma base_gram (a : Coin) (T : V) (hx : X ⊆ S) (hy : Y ⊆ S) :
    wt a (X ∪ Y ∪ T) = wt a T *
      ∑ U ∈ (S \ T).powerset, variance a U *
        coord a (S \ T) (X \ T) U * coord a (S \ T) (Y \ T) U := by
  rw [← gram a (sdiff_subset_sdiff hx (subset_refl T))
    (sdiff_subset_sdiff hy (subset_refl T))]
  have hh : X ∪ Y ∪ T = T ∪ ((X \ T) ∪ (Y \ T)) := by ext; simp; tauto
  rw [hh,wt,wt,wt,prod_union (by rw [← union_sdiff_distrib]; exact disjoint_sdiff)]

lemma block_gram (a : Coin) (S T : V) (c : M) :
    block S c (fun X Y => wt a (X ∪ Y ∪ T)) =
      wt a T * totalCost a (S \ T) (proj a S c T) := by
  have he : totalCost a (S \ T) (proj a S c T) =
      ∑ U ∈ (S \ T).powerset, unitCost a (proj a S c T) U := by
    refine sum_subset (filter_subset _ _) fun U hu hh => ?_
    have hc : 3 < U.card := by
      exact lt_of_not_ge (fun h => hh (mem_filter.mpr ⟨hu,h⟩))
    simp [unitCost,proj_zero a S c T hc]
  rw [he]
  calc
    _ = ∑ X ∈ three S, ∑ Y ∈ three S, ∑ U ∈ (S \ T).powerset,
        c X * c Y * (wt a T * (variance a U * coord a (S \ T) (X \ T) U *
          coord a (S \ T) (Y \ T) U)) := by
      refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
      rw [← Finset.mul_sum,← Finset.mul_sum,
        ← base_gram a T (in_three.mp hx).1 (in_three.mp hy).1]
    _ = _ := by
      simp_rw [sum_comm (s := three S) (t := (S \ T).powerset)]
      rw [Finset.mul_sum]
      refine sum_congr rfl fun U _ => ?_
      rw [unitCost,proj,sq,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
      refine sum_congr rfl fun X _ => ?_
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
      exact sum_congr rfl fun Y _ => by ring

lemma norm (a : Coin) (S : V) (c : M) :
    Octa.E a S (cubic S c ^ 2) = totalCost a S (proj a S c ∅) := by
  have hh := read_block a c (empty_subset S)
  have he : cubic S c ^ 2 * Marked.test ∅ = cubic S c ^ 2 := by ext; simp [Marked.test]
  rw [he] at hh
  rw [hh]
  refine Eq.trans ?_ ((block_gram a S ∅ c).trans (by simp [wt]))
  refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
  have h1 := (in_three.mp hx).2
  have h2 := (in_three.mp hy).2
  have h3 := card_union_le X Y
  have hn : ¬ Balanced (X ∪ Y ∪ ∅) := by
    rw [union_empty]
    intro h
    have := h.card
    omega
  simp only [Octa.kernel,ite_eq_right hn]

lemma split (a : Coin) (c : M) (ht : T ⊆ S) (hc : T.card = 2) :
    Octa.E a S (cubic S c ^ 2 * Marked.test T) =
      wt a T * totalCost a (S \ T) (proj a S c T) - block S c (link a T) := by
  rw [read_block a c ht,← block_gram]
  unfold block
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun X hx => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun Y hy => ?_
  simp only [parted a (in_three.mp hx).2 (in_three.mp hy).2 hc,mul_sub]


lemma general_bill (c b : M) {H : V} (hc : S \ T ⊆ H)
    (htop : ∀ X ∈ three S, Disjoint X T → X.card = 3 → b X = c X)
    (ht : T.card = 2) (ha : ∀ i, a.p i ≤ σ)
    (hu : ∀ n, a.total n ≤ 2) (hs : σ ≤ 1/10) :
    |block S c (link a T)| ≤ 75 * σ * wt a T * totalCost a H b := by
  let d := fun X Y => ((c X)^2 + (c Y)^2) / 2 * link a T X Y
  have he : |block S c (link a T)| ≤ ∑ X ∈ three S, ∑ Y ∈ three S, d X Y := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun X _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y _ => ?_)
    have hl := link_pos a T X Y
    rw [abs_mul,abs_of_nonneg hl,abs_mul]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith only [sq_nonneg (|c X|-|c Y|),sq_abs (c X),sq_abs (c Y)]) hl
  have ht' : (∑ X ∈ three S, ∑ Y ∈ three S, c Y ^ 2 * link a T X Y) =
      (∑ X ∈ three S, ∑ Y ∈ three S, c X ^ 2 * link a T X Y) := by
    rw [sum_comm]
    exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => by rw [link_symm]
  have hb : (∑ X ∈ three S, ∑ Y ∈ three S, d X Y) =
      ∑ X ∈ three S, c X ^ 2 * ∑ Y ∈ three S, link a T X Y := by
    unfold d
    simp only [div_mul_eq_mul_div,add_mul,← Finset.sum_div,sum_add_distrib,Finset.mul_sum]
    rw [ht']
    ring
  refine he.trans_eq hb |>.trans ?_
  have hsub : three (S \ T) ⊆ three S := fun _ h =>
    in_three.mpr ⟨(in_three.mp h).1.trans sdiff_subset,(in_three.mp h).2⟩
  have hsub' : three (S \ T) ⊆ three H := fun _ h =>
    in_three.mpr ⟨(in_three.mp h).1.trans hc,(in_three.mp h).2⟩
  have hzero (X) (hx : X ∈ three S) (hn : X ∉ three (S \ T)) :
      c X ^ 2 * ∑ Y ∈ three S, link a T X Y = 0 := by
    have hh : ¬Disjoint X T := by
      intro hd
      exact hn (in_three.mpr ⟨fun _ hi =>
        mem_sdiff.mpr ⟨(in_three.mp hx).1 hi,disjoint_left.mp hd hi⟩,(in_three.mp hx).2⟩)
    suffices he : ∑ Y ∈ three S, link a T X Y = 0 by rw [he,mul_zero]
    refine sum_eq_zero fun Y hy => ?_
    have hf : ¬ Balanced (X ∪ Y ∪ T) := by
      intro hb
      have hi := hb.card
      have h₁ := card_union_le X Y
      have h₂ := card_union_le (X ∪ Y) T
      have h₃ := (in_three.mp hx).2
      have h₄ := (in_three.mp hy).2
      exact hh (Disjoint.mono_left subset_union_left
        (show Disjoint (X ∪ Y) T by rw [← card_union_eq_card_add_card]; omega))
    rw [link,ite_eq_right hf]
  rw [← sum_subset hsub hzero,totalCost,Finset.mul_sum]
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 75)
    ((a.pos 0).trans (ha 0))) (wt_pos a T)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub' fun _ _ _ =>
    mul_nonneg hp (unit_pos _ _ _))
  refine sum_le_sum fun X hx => ?_
  refine (mul_le_mul_of_nonneg_left (row (hsub hx) ht ha hu hs) (sq_nonneg _)).trans ?_
  split_ifs with hz
  · rw [unitCost,htop _ (hsub hx) (Disjoint.mono_left (in_three.mp hx).1 sdiff_disjoint) hz]
    exact le_of_eq (by ring)
  · rw [mul_zero]
    exact mul_nonneg hp (unit_pos _ _ _)


lemma bill (c : M) (S : V) (ht : T.card = 2) (ha : ∀ i, a.p i ≤ σ)
    (hu : ∀ n, a.total n ≤ 2) (hs : σ ≤ 1/10) :
    |block S c (link a T)| ≤ 75 * σ * wt a T * totalCost a S (proj a S c ∅) :=
  general_bill c _ sdiff_subset (fun _ hx _ hh => proj_top a S c hx hh) ht ha hu hs

lemma given_top (a : Coin) (S T : V) (c : M) (hu : X ∈ three S)
    (hd : Disjoint X T) (hc : X.card = 3) : proj a S c T X = c X := by
  unfold proj
  rw [sum_eq_single_of_mem X hu]
  · have hb : ∏ i ∈ X, bit X i = 1 := prod_eq_one fun _ hi => by simp [bit,hi]
    have hs : ∏ i ∈ (S \ T) \ X, base a X i = 1 :=
      prod_eq_one fun _ hi => by simp [base,(mem_sdiff.mp hi).2]
    simp only [sdiff_eq_self_of_disjoint hd,coord,hb,hs,mul_one]
  · intro Y hy hn
    have hh : ¬X ⊆ Y \ T := fun hs =>
      hn (eq_of_subset_of_card_le (hs.trans sdiff_subset) ((in_three.mp hy).2.trans_eq hc.symm)).symm
    obtain ⟨i,hi,ho⟩ := not_subset.mp hh
    rw [coord,prod_eq_zero hi (by simp [bit,ho]),zero_mul,mul_zero]

lemma given_nonneg (c : M) (ht : T ⊆ S) (hc : T.card = 2) (ha : ∀ i, a.p i ≤ σ)
    (hu : ∀ n, a.total n ≤ 2) (hs : σ ≤ 1/100) :
    0 ≤ Octa.E a S (cubic S c ^ 2 * Marked.test T) := by
  have he := general_bill c _ (subset_refl (S \ T)) (fun _ hx => given_top a S T c hx)
    hc ha hu (hs.trans (by norm_num))
  rw [split a c ht hc,sub_nonneg]
  refine (le_abs_self _).trans (he.trans ?_)
  rw [mul_assoc (75 * σ)]
  exact mul_le_of_le_one_left (mul_nonneg (wt_pos a _) (total_pos _ _ _)) (by linarith)

end Erdos749.Moment.Localize
