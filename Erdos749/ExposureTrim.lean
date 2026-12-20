import Erdos749.ExposureSoft

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Remove the delayed start in the cap constraint. The finite deletion
at the front costs at most a sum of first moments on each late target.
Truncation also extends the cap past the end of the observation horizon. -/

variable {a : Coin} {n K N M c d : ℕ} {v : Draw Bits} {z : ℝ}

def window (K N : ℕ) (F : Bits) := (F ∩ range N) \ range K

def trim (a : Coin) (K : ℕ) : Coin where
  p i := if i < K then 0 else a.p i
  pos i := by split_ifs; exact le_rfl; exact a.pos i
  bound i := by split_ifs; norm_num; exact a.bound i

lemma trimmed (hv : matchD d a (range M) v) (hn : N ≤ M) :
    matchD d (trim a K) (range N) (v.map (window K N)) := by
  intro U hu hd
  rw [Draw.map_E]
  by_cases hh : ∃ i ∈ U, i < K
  · obtain ⟨i,hi,hl⟩ := hh
    have hx (F : Bits) : ¬ U ⊆ window K N F :=
      fun h => (mem_sdiff.mp (h hi)).2 (mem_range.mpr hl)
    rw [prod_eq_zero hi (by simp [trim,hl])]
    simp only [query,ite_eq_right (hx _),Draw.const]
  push Not at hh
  have he (F : Bits) : U ⊆ window K N F ↔ U ⊆ F := by
    refine ⟨fun h _ hi => (mem_inter.mp (mem_sdiff.mp (h hi)).1).1,fun h i hi => ?_⟩
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨h hi,hu hi⟩,fun h => (hh i hi).not_gt (mem_range.mp h)⟩
  simp only [query,he]
  refine Eq.trans (hv _ (hu.trans (range_mono hn)) hd) ?_
  exact prod_congr rfl fun i hi => by simp [trim,(hh i hi).not_gt]

lemma rep_mono {A B : Set ℕ} (h : A ⊆ B) (n) : sumRep A n ≤ sumRep B n := by
  rw [sumRep_def,sumRep_def]
  apply card_le_card
  intro x hx
  obtain ⟨h0,h1,h2⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h0,h h1,h h2⟩

lemma rep_zero (F : Bits) (n) :
    sumRep (↑F : Set ℕ) n = 0 ↔ ∀ i j : ℕ, i+j=n → i ∈ F → j ∉ F := by simp

lemma window_cap (F : Bits) (h : n < K ∨ sumRep (↑F : Set ℕ) n ≤ c) :
    Budget c n N (window K N F) := by
  refine ⟨fun _ hi => (mem_inter.mp (mem_sdiff.mp hi).1).2,?_⟩
  rcases h with hn|hc
  · rw [(rep_zero (window K N F) n).mpr (fun i _ he hi => ((mem_sdiff.mp hi).2
      (mem_range.mpr (by omega))).elim)]
    exact Nat.zero_le _
  · exact (rep_mono (fun _ hi => (mem_inter.mp (mem_sdiff.mp hi).1).1) n).trans hc

def toll (K n : ℕ) (F : Bits) := ∑ i ∈ range K, query {n-i} F

lemma toll_one {F : Bits} {i : ℕ} (hi : i < K) (hf : n-i ∈ F) : 1 ≤ toll K n F := by
  calc
    _ = query {n-i} F := by simp [query,hf]
    _ ≤ _ := single_le_sum (f := fun i => query {n-i} F)
      (by intros; unfold query; split <;> norm_num) (mem_range.mpr hi)

lemma window_miss (F : Bits) (hn : n < N) :
    miss n (window K N F) ≤ miss n F + toll K n F := by
  have ht : 0 ≤ toll K n F := sum_nonneg fun _ _ => by unfold query; split <;> norm_num
  unfold miss
  split_ifs with hs hf
  · linarith only [ht]
  · rw [rep_zero] at hs hf
    push Not at hf
    obtain ⟨i,j,he,hi,hj⟩ := hf
    rw [zero_add]
    by_cases h₁ : i < K
    · exact toll_one h₁ (by rwa [show n-i=j by omega])
    by_cases h₂ : j < K
    · exact toll_one h₂ (by rwa [show n-j=i by omega])
    exfalso
    refine hs i j he ?_ ?_
    · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi,mem_range.mpr (by omega)⟩,mt mem_range.mp h₁⟩
    · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hj,mem_range.mpr (by omega)⟩,mt mem_range.mp h₂⟩
  · linarith only [ht]
  · linarith only [ht]

lemma cost (hd : 1 ≤ d) (hn : n < M) (hv : matchD d a (range M) v) :
    v.E (toll K n) = ∑ i ∈ range K, a.p (n-i) := by
  unfold toll
  rw [v.sum_E]
  refine sum_congr rfl fun i _ => ?_
  rw [hv _ (singleton_subset_iff.mpr (mem_range.mpr (by omega))) (by simpa using hd),
    prod_singleton]

/-- No delayed start for the local caps (and no horizon condition on n).
For targets inside the horizon we pay the envelope e(n) in missed hits. -/
def Enveloped (d c : ℕ) (a : Coin) (e : ℕ → ℝ) :=
  ∀ n N, ∃ v, Draw.On v (Budget c n N) ∧ matchD d a (range N) v ∧
    (n < N → v.E (miss n) ≤ e n)

lemma envelope (hd : 1 ≤ d) (ha : Tendsto a.p atTop (𝓝 0)) (h : Soft z a d c) :
    ∃ b : Coin, ∃ e : ℕ → ℝ, Tendsto b.p atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 z) ∧
      Enveloped d c b e := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  let e (n : ℕ) := if n < K then (1:ℝ) else z + ∑ i ∈ range K, a.p (n-i)
  refine ⟨trim a K,e,?_,?_,?_⟩
  · apply ha.congr'
    filter_upwards [eventually_ge_atTop K] with i hi
    simp [trim,hi.not_gt]
  · have hs : Tendsto (fun n => ∑ i ∈ range K, a.p (n-i)) atTop (𝓝 0) := by
      have hh (i : ℕ) (_ : i ∈ range K) :
          Tendsto (fun n => a.p (n-i)) atTop (𝓝 0) := by
        apply ha.comp
        exact tendsto_atTop.2 fun b => (eventually_ge_atTop (b+i)).mono fun _ hn =>
          (show b ≤ _ by omega)
      simpa using tendsto_finsetSum _ hh
    rw [← add_zero z]
    apply (hs.const_add z).congr'
    filter_upwards [eventually_ge_atTop K] with n hn
    simp [e,hn.not_gt]
  intro n N
  by_cases hn : n < K
  · let v := Draw.coin a (range N)
    have ho := Draw.on_coin a (range N)
    refine ⟨v.map (window K N),ho.map (fun F _ => window_cap F (.inl hn)),
      trimmed (coin_match _ _ _) le_rfl,?_⟩
    intro _
    rw [Draw.map_E,← v.const (e n)]
    exact ho.mono fun F _ => by simp only [e,ite_eq_left hn,miss]; split <;> norm_num
  let M := max N (n+1)
  have hm : n < M := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  obtain ⟨v,hv,he,hq⟩ := hK n (le_of_not_gt hn) M hm
  refine ⟨v.map (window K N),hv.map (fun F hf => window_cap F (.inr hf.2)),
    trimmed hq (le_max_left _ _),?_⟩
  intro hi
  rw [Draw.map_E]
  calc
    _ ≤ v.E (miss n + toll K n) := hv.mono fun F _ => window_miss F hi
    _ ≤ _ := by
      rw [map_add,cost hd hm hq]
      simpa only [e,ite_eq_right hn] using add_le_add_left he (∑ i ∈ range K, a.p (n-i))

end Erdos749.Moment.Exposure
