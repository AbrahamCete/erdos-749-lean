import Erdos749.SevenDebtPoint

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked Erdos749.Moment.PowerDebt
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.SevenDebt

/-! A fixed nonzero early marginal charges a constant price on a
translate of the entire support. The diagonal is negligible there. -/

variable {a : Coin} {n N K i : ℕ} {S : Finset ℕ} {H : Seq}

def supp (a : Coin) (N) := (range N).filter fun j => 0 < a.p j

lemma pairs (a : Coin) (hs : S ⊆ range N) :
    ∑ n ∈ S, ((live a n).card:ℝ) ≤ ((supp a N).card:ℝ)^2 := by
  have he (n j : ℕ) (hn : n ∈ S) (hj : j ∈ live a n) :
      (j,n-j) ∈ supp a N ×ˢ supp a N := by
    obtain ⟨hl,hp⟩ := mem_filter.mp hj
    have := (slot n j).mp hl
    have := mem_range.mp (hs hn)
    have hx : 0 < a.p j := lt_of_le_of_ne (a.pos _) fun hh =>
      (by simp [Coin.prob,← hh] at hp)
    have hy : 0 < a.p (n-j) := lt_of_le_of_ne (a.pos _) fun hh =>
      (by simp [Coin.prob,← hh] at hp)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hx⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),hy⟩⟩
  have hh : (S.sigma (live a)).card ≤ (supp a N ×ˢ supp a N).card := by
    refine card_le_card_of_injOn (fun x => (x.2,x.1-x.2)) (fun x hx =>
      he _ _ (mem_sigma.mp hx).1 (mem_sigma.mp hx).2) ?_
    rintro ⟨x,j⟩ hx ⟨y,k⟩ hy heq
    have hx' := (slot x j).mp (mem_filter.mp (mem_sigma.mp hx).2).1
    have hy' := (slot y k).mp (mem_filter.mp (mem_sigma.mp hy).2).1
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl,hjk⟩ := heq
    have : x = y := by omega
    rw [this]
  rw [card_sigma,card_product,← sq] at hh
  exact_mod_cast hh

def Along (a : Coin) (H : Seq) :=
  ∀ᶠ n in atTop, ∃ N v, Seven a n N v ∧ missed n N v ≤ H n

theorem pivot (ha : Tendsto a.p atTop (𝓝 0)) (h : Along a H) (hi : 0 < a.p i) :
    ∀ᶠ j in atTop, 0 < a.p j → a.p i / 10 ≤ H (i+j) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((PowerDebt.small_late ha).and h)
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ha.eventually_le_const
    (by positivity : 0 < a.p i / 10))
  filter_upwards [eventually_ge_atTop (K+2*B+i+1)] with j hj
  intro hp
  obtain ⟨hl,N,v,hv,hh⟩ := hK (i+j) (by omega)
  have he : i ∈ live a (i+j) := mem_filter.mpr
    ⟨(slot _ _).mpr (by omega),by simpa [Coin.prob] using mul_pos hi hp⟩
  have hm : midProb a (i+j) ≤ a.p i / 10 := by
    unfold midProb
    split
    · exact hB _ (by omega)
    · positivity
  have ht := (le_max_left _ _).trans (hv.peak hl he)
  linarith only [ht,hv.toVertices.loss,hm,hh]

lemma translates (a : Coin) (hH : ∀ n, 0 ≤ H n) {e : ℝ} (he : 0 < e)
    (hh : ∀ j ≥ K, 0 < a.p j → e ≤ H (i+j)) (N) :
    e*(supp a N).card ≤ e*((K:ℝ)+i) + ∑ n ∈ range N, H n := by
  let T := (supp a N).filter fun j => K ≤ j ∧ i+j < N
  have hs : supp a N ⊆ range K ∪ Ico (N-i) N ∪ T := by
    intro j hj
    have := mem_range.mp (mem_filter.mp hj).1
    simp only [T,mem_union,mem_range,mem_Ico,mem_filter,hj,true_and]
    omega
  have hc : (supp a N).card ≤ K+i+T.card := by
    have h1 := (card_le_card hs).trans (card_union_le _ T)
    have h2 := card_union_le (range K) (Ico (N-i) N)
    rw [card_range,Nat.card_Ico] at h2
    omega
  have hu : ∑ _ ∈ T, e ≤ ∑ n ∈ range N, H n := by
    refine sum_le_sum_of_injOn (fun j => i+j) (fun _ _ _ _ hh => Nat.add_left_cancel hh)
      ?_ (fun j hj => hh _ (mem_filter.mp hj).2.1 (mem_filter.mp (mem_filter.mp hj).1).2)
      (fun j _ _ => hH j)
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (mem_filter.mp hj).2.2
  rw [sum_const,nsmul_eq_mul] at hu
  have hc' : ((supp a N).card:ℝ) ≤ K+(i:ℝ)+T.card := by exact_mod_cast hc
  linarith only [hu,mul_le_mul_of_nonneg_left hc' he.le]

theorem support_price (ha : Tendsto a.p atTop (𝓝 0)) (hH : ∀ n, 0 ≤ H n)
    (h : Along a H) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, ((supp a N).card:ℝ) ≤ C*(1+∑ n ∈ range N, H n) := by
  by_cases hh : ∃ i, 0 < a.p i
  · obtain ⟨i,hi⟩ := hh
    obtain ⟨K,hK⟩ := eventually_atTop.1 (pivot ha h hi)
    let e := a.p i / 10
    have he : 0 < e := by unfold e; positivity
    refine ⟨(K:ℝ)+i+1/e,by positivity,fun N => ?_⟩
    have hs : 0 ≤ ∑ j ∈ range N, H j := sum_nonneg fun j _ => hH j
    have hu := translates a hH he hK N
    apply le_of_mul_le_mul_left _ he
    rw [← mul_assoc e, mul_add e (_+_),mul_one_div_cancel he.ne']
    linarith only [hu,mul_nonneg (by positivity : 0 ≤ e*((K:ℝ)+i)) hs]
  refine ⟨1,by norm_num,fun N => ?_⟩
  have he : supp a N = ∅ := by
    ext j
    simp [supp,show ¬ 0 < a.p j from fun hp => hh ⟨j,hp⟩]
  rw [he,card_empty,Nat.cast_zero,one_mul]
  exact add_nonneg (by norm_num) (sum_nonneg fun j _ => hH j)

end Erdos749.Moment.SevenDebt
