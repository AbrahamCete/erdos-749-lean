import Erdos749.CrownSquare

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


/-!
A twelfth-order finite difference of a patch vanishes unless every
unforced bit is read by the patch or has a possible mate in its panel.
Expose those bits singly or in pairs at one of the tested targets.
-/

def Demand (T B P D : V) :=
  ∀ i ∈ D, i ∈ B ∨ ∃ j ∈ P ∪ D, j ≠ i ∧ i+j ∈ T

def bits (T B P : V) : V := B ∪ image₂ (· - ·) T P

def doubles (T : V) :=
  (T.sigma slots).image (fun z => ({z.2,z.1-z.2}:V))

def actions (T B P : V) :=
  ((bits T B P).image (fun i => ({i}:V))) ∪ doubles T

lemma Demand.next (h : Demand T B P D) (A : V) : Demand T B (P ∪ A) (D \ A) := by
  intro i hi
  refine (h i (mem_sdiff.mp hi).1).imp id ?_
  rintro ⟨j,hj,h1,h2⟩
  refine ⟨j,?_,h1,h2⟩
  rcases mem_union.mp hj with hp | hd
  · exact mem_union_left _ (mem_union_left _ hp)
  by_cases ha : j ∈ A
  · exact mem_union_left _ (mem_union_right _ ha)
  exact mem_union_right _ (mem_sdiff.mpr ⟨hd,ha⟩)

lemma double_mem (hne : j ≠ i) (hs : i+j ∈ T) : ({i,j}:V) ∈ doubles T := by
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · refine mem_image.mpr ⟨⟨i+j,j⟩,mem_sigma.mpr ⟨hs,mem_range.mpr (by dsimp;omega)⟩,?_⟩
    simp [pair_comm]
  refine mem_image.mpr ⟨⟨i+j,i⟩,mem_sigma.mpr ⟨hs,mem_range.mpr (by dsimp;omega)⟩,?_⟩
  simp

lemma move_size (hx : X ∈ actions T B P) : X.Nonempty ∧ X.card ≤ 2 := by
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  exact ⟨insert_nonempty _ _,card_insert_le _ _ |>.trans (by simp)⟩

lemma Demand.move (h : Demand T B P D) (hd : D.Nonempty) : Zenith.Draw (actions T B P) D := by
  obtain ⟨i,hi⟩ := hd
  have he (hx : i ∈ bits T B P) : Zenith.Draw (actions T B P) D :=
    ⟨{i},mem_union_left _ (mem_image_of_mem _ hx),singleton_subset_iff.mpr hi⟩
  rcases h i hi with hh|⟨j,hj,hn,hs⟩
  · exact he (mem_union_left _ hh)
  rcases mem_union.mp hj with hp|hu
  · exact he (mem_union_right _ (mem_image₂.mpr ⟨_,hs,j,hp,by simp⟩))
  exact ⟨{i,j},mem_union_right _ (double_mem hn hs),
    insert_subset hi (singleton_subset_iff.mpr hu)⟩

lemma doubles_le (h : Sparse a δ σ) (T : V) :
    weightSum a (doubles T) ≤ T.card*2 := by
  apply (sum_image_le_of_nonneg (fun _ _ => wt_pos a _)).trans
  rw [sum_sigma]
  have hh (n) (_ : n ∈ T) :
      ∑ i ∈ slots n, wt a {i,n-i} ≤ 2 := by
    refine le_trans (le_of_eq ?_) ((h.total n).trans (by linarith only [h.pos]))
    refine sum_congr rfl fun i hi => ?_
    have he : i < (n+1)/2 := mem_range.mp hi
    rw [wt,prod_insert (by simp;omega),prod_singleton,Coin.prob]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hh

lemma actions_le (h : Sparse a δ σ) (hu : σ ≤ 1) (hp : P.card ≤ 36)
    (ht : T.card ≤ s) (hb : B.card*σ ≤ 1) :
    weightSum a (actions T B P) ≤ 64*(s+1:ℝ) := by
  apply (split_le a (fun _ hd => mem_union.mp hd)).trans
  have hh (i : ℕ) (_ : i ∈ bits T B P) : wt a {i} ≤ σ := by simpa [wt] using h.pointwise i
  have hi : weightSum a ((bits T B P).image (fun i => ({i}:V))) ≤
      (bits T B P).card • σ := by
    apply (sum_image_le_of_nonneg (fun _ _ => wt_pos a _)).trans
    exact sum_le_card_nsmul _ _ _ hh
  apply (add_le_add hi (doubles_le h T)).trans
  rw [nsmul_eq_mul]
  have hg : ((bits T B P).card:ℝ) ≤ B.card + s*36 := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left
      ((card_image₂_le _ _ _).trans (Nat.mul_le_mul ht hp)) _)
  have he : (T.card:ℝ) ≤ s := by exact_mod_cast ht
  linarith only [hb,he,mul_le_mul_of_nonneg_right hg h.size_pos.le,
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) s),Nat.cast_nonneg (α := ℝ) s]

lemma demand_price (h : Sparse a δ σ) (hu : σ ≤ 1) (ht : T.card ≤ s)
    (hb : B.card*σ ≤ 1) (hp : P.card + 2*k ≤ 36)
    (hc : ∀ D ∈ C, Demand T B P D ∧ D.card ≤ k) :
    weightSum a C ≤ (128*(s+1:ℝ))^k := by
  induction k generalizing P C with
  | zero =>
    rw [pow_zero]
    exact empty_le a fun _ hd => card_eq_zero.mp (Nat.eq_zero_of_le_zero (hc _ hd).2)
  | succ k ih =>
    apply (nonempty_part a C).trans
    have hh : weightSum a (C.filter Finset.Nonempty) ≤
        64*(s+1:ℝ) * (128*(s+1:ℝ))^k := by
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (actions_le h hu (by omega : P.card ≤ 36) ht hb) (by positivity))
      apply shave
      · intro D hd
        exact (hc _ (mem_filter.mp hd).1).1.move (mem_filter.mp hd).2
      intro X hx G hg he
      obtain ⟨h1,h2⟩ := move_size hx
      apply ih (P := P ∪ X) (by have := card_union_le P X;omega)
      intro Z hz
      obtain ⟨D,hd,rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hc'⟩ := hc _ (mem_filter.mp (hg hd)).1
      refine ⟨ha.next X,?_⟩
      rw [card_sdiff_of_subset (he D hd)]
      have := card_pos.mpr h1;omega
    rw [pow_succ]
    have hg : 1 ≤ (128*(s+1:ℝ))^k := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])
    linarith only [hg,hh,show 0 ≤ (s:ℝ)*(128*(s+1:ℝ))^k by positivity]

end Erdos749.Moment.Crown
