import Erdos749.CubeBottom

/-! Interpolate from just the light hits, keeping one as an anchor. -/

open Finset
noncomputable section
namespace Erdos749.Moment

def bound (M d : ℕ) := 33*M+d+2

def tails (M n : ℕ) := ((slots n \ range (9*M)).powerset.filter fun U => 24*M < U.card)

def charge (g n : ℕ) (f : Finset ℕ → ℝ) (U F : Finset ℕ) :=
  (2:ℝ)^U.card * if U ⊆ hits n F then safe g n f (F \ ends n U) else 0

lemma charge_pos (g n f U F) : 0 ≤ charge g n f U F := by
  apply mul_nonneg (by positivity)
  split; exact safe_pos _ _ _ _; exact le_rfl

lemma hits_sub (n F) : hits n F ⊆ slots n := filter_subset _ _

lemma hit_bound (n F) : count n F ≤ (n+1)/2 := by
  simpa [count,slots] using card_le_card (hits_sub n F)

lemma anchor {M d n : ℕ} {F : Finset ℕ} (h : bound M d < count n F) :
    ∃ B ⊆ hits n F, B ⊆ slots n \ range (9*M) ∧ B.card < count n F ∧
      count n F ≤ B.card + (9*M+1) := by
  let T := hits n F \ range (9*M)
  have he : count n F ≤ T.card + 9*M := by
    simpa [count,T] using card_le_card_sdiff_add_card (s := hits n F) (t := range (9*M))
  unfold bound at h
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < T.card)
  have ht : T.card ≤ count n F := card_le_card sdiff_subset
  refine ⟨T.erase i,(erase_subset i T).trans sdiff_subset, (erase_subset i T).trans
    (sdiff_subset_sdiff_left _ (hits_sub n F)),?_⟩
  rw [card_erase_of_mem hi]
  omega

lemma top_point {M d n : ℕ} {f : Finset ℕ → ℝ} (h : Cube n d f) (F : Finset ℕ) :
    high (bound M d) n f F ≤ ∑ U ∈ tails M n, charge (bound M d) n f U F := by
  unfold high
  split
  · next hx =>
    obtain ⟨B,hb,hs,hh,hl⟩ := anchor hx
    have hu := hb.trans (hits_sub _ _)
    have he := interpolate (B := B) (d := d) (f := fun U => f ((F \ ends n B) ∪ ends n U))
      (fun W hw => h _ W (hw.trans hu))
    rw [toggle hb (Subset.refl B),sdiff_self,show ends n ⊥ = ∅ by simp [ends],sdiff_empty] at he
    apply le_trans he
    rw [← sum_filter]
    apply sum_le_sum_of_injOn (fun V => B \ V)
    · intro V hv W hw heq
      have hv' := mem_powerset.mp (mem_filter.mp hv).1
      have hw' := mem_powerset.mp (mem_filter.mp hw).1
      exact (Finset.sdiff_sdiff_eq_self hv').symm.trans
        ((congrArg (fun U => B \ U) heq).trans (Finset.sdiff_sdiff_eq_self hw'))
    · intro U hU
      obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
      obtain ⟨hv,hc⟩ := mem_filter.mp hV
      refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hs),?_⟩
      rw [card_sdiff_of_subset (mem_powerset.mp hv)]
      unfold bound at hx
      omega
    · intro V hV
      obtain ⟨hv,hc⟩ := mem_filter.mp hV
      have hv' := mem_powerset.mp hv
      have ha : B \ V ⊆ hits n F := sdiff_subset.trans hb
      have hh' : 0 < count n (F \ ends n (B \ V)) ∧
          count n (F \ ends n (B \ V)) ≤ bound M d := by
        unfold count
        rw [hits_del F (ha.trans (hits_sub _ _)),card_sdiff_of_subset ha,card_sdiff_of_subset hv']
        unfold count bound at *
        omega
      rw [toggle hb hv',charge,ite_eq_left ha,safe,ite_eq_left hh']
    · exact fun _ _ _ => charge_pos _ _ _ _ _
  · exact sum_nonneg fun _ _ => charge_pos _ _ _ _ _

lemma top_charge (b : Coin) {M d n N : ℕ} {f : Finset ℕ → ℝ}
    (h : Cube n d f) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ρ * ∑ U ∈ (slots n).powerset,
      (if 24*M < U.card then 4^U.card * b.cost n U else 0) ≤ 1)
    (hn : n < N)
    (hs : ∀ i, 9*M ≤ i → b.p i ≤ 1/3) (ht : ∀ i, 16*M ≤ i → b.p i ≤ 1/4) :
    ρ * b.E (range N) (high (bound M d) n f) ≤ b.E (range N) (safe (bound M d) n f) := by
  let g := bound M d
  by_cases hh : n < 32*M
  · have hz : high g n f = fun _ => 0 := by
      funext F
      have hi := hit_bound n F
      simp only [high,ite_eq_right (by unfold g bound; omega : ¬g < count n F)]
    rw [hz, Coin.const,mul_zero]
    exact b.nonneg (safe_pos _ _ _)
  have he := b.mono (range N) (top_point (M := M) h)
  rw [Coin.sum _ _ _ (charge g n f)] at he
  have hp : 0 ≤ b.E (range N) (safe g n f) := b.nonneg (safe_pos _ _ _)
  have hx : ∑ U ∈ tails M n, b.E (range N) (charge g n f U) ≤
      (∑ U ∈ (slots n).powerset, if 24*M < U.card then 4^U.card * b.cost n U else 0) *
        b.E (range N) (safe g n f) := by
    rw [← sum_filter, Finset.sum_mul]
    apply sum_le_sum_of_injOn id (Set.injOn_id _)
    · rw [image_id]
      intro U hU
      obtain ⟨hu,hl⟩ := mem_filter.mp hU
      exact mem_filter.mpr ⟨powerset_mono.mpr sdiff_subset hu,hl⟩
    · intro U hU
      have hu := mem_powerset.mp (mem_filter.mp hU).1
      have ha := hu.trans sdiff_subset
      have hc (i) (hi : i ∈ U) : b.p i ≤ 1/3 ∧ b.p (n-i) ≤ 1/4 := by
        have hx := (slot _ _).mp (ha hi)
        have h9 := (mem_sdiff.mp (hu hi)).2
        rw [mem_range] at h9
        exact ⟨hs i (by omega),ht _ (by omega)⟩
      unfold charge
      rw [Coin.scale]
      apply le_trans (mul_le_mul_of_nonneg_left (b.drop_cost hn ha hc (safe_pos g n f))
        (by positivity))
      simp only [id_eq,show (4:ℝ) = 2*2 by norm_num,mul_pow]
      exact le_of_eq (by ring)
    · exact fun _ _ _ => mul_nonneg (mul_nonneg (by positivity) (b.cost_pos _ _)) hp
  apply le_trans (mul_le_mul_of_nonneg_left (he.trans hx) hρ)
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hp hc

theorem top (b : Coin) {M d n N : ℕ} {f : Finset ℕ → ℝ}
    (h : Cube n d f) (hm : b.total n ≤ 2*M) (hn : n < N)
    (hs : ∀ i, 9*M ≤ i → b.p i ≤ 1/3) (ht : ∀ i, 16*M ≤ i → b.p i ≤ 1/4) :
    3 * b.E (range N) (high (bound M d) n f) ≤ b.E (range N) (safe (bound M d) n f) := by
  exact top_charge b h (by norm_num) (b.tail_budget hm) hn hs ht

end Erdos749.Moment
