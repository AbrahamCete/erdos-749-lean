import Erdos749.SextetPrice

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

def Batch (P : V) (N k : ℕ) (C : Finset V) :=
  ∀ D ∈ C, D ⊆ range N ∧ Reach P D ∧ D.card ≤ k

lemma Batch.subset {E : Finset V} (h : Batch P N k C) (he : E ⊆ C) :
    Batch P N k E := fun _ h' => h _ (he h')

lemma Batch.drop (h : Batch P N (k+1) C) (hx : X.Nonempty) (he : ∀ D ∈ C, X ⊆ D) :
    Batch (P ∪ X) N k (C.image (· \ X)) := by
  intro Z hz
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hz
  obtain ⟨hr,hh,hk⟩ := h _ hd
  refine ⟨sdiff_subset.trans hr,hh.next X,?_⟩
  rw [card_sdiff_of_subset (he D hd)]
  have := card_pos.mpr hx;omega

lemma single_price {L : ℝ} (h : Size a N σ K) (hp : P.card ≤ 30)
    (hb : Batch P N (k+1) C) (hs : ∀ D ∈ C, Singled P D)
    (ih : ∀ Q : V, Q.card ≤ P.card+2 → ∀ E, Batch Q N k E → weightSum a E ≤ L)
    (hl : 0 ≤ L) : weightSum a C ≤ (K/4)*σ*L := by
  let F (i : ℕ) := C.filter fun D => i ∈ D
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.singles hp) hl)
  apply attach (F := F)
  · intro D hd
    obtain ⟨i,hi,he⟩ := hs D hd
    exact ⟨i,he,mem_filter.mpr ⟨hd,hi⟩⟩
  · intro i _ D hd
    exact singleton_subset_iff.mpr (mem_filter.mp hd).2
  · intro i _
    have hh := (hb.subset (filter_subset (fun D => i ∈ D) C)).drop (singleton_nonempty i)
      (fun _ hd => singleton_subset_iff.mpr (mem_filter.mp hd).2)
    exact ih _ ((card_union_le _ _).trans (by simp)) _ hh

def PairMove (P D : V) := ∃ i ∈ D, ∃ j ∈ D, j ≠ i ∧ Mutual P i j

lemma pair_price {L : ℝ} {B : V → V → Prop} (h : Size a N σ K) (hp : P.card ≤ 30)
    (hb : Batch P N (k+1) C)
    (hs : ∀ D ∈ C, ∃ i ∈ D, ∃ j ∈ D, j ≠ i ∧ Mutual P i j ∧
      B (P ∪ {i,j}) (D \ {i,j}))
    (ih : ∀ Q : V, Q.card ≤ P.card+2 → ∀ E, Batch Q N k E →
      (∀ D ∈ E, B Q D) → weightSum a E ≤ L)
    (hl : 0 ≤ L) : weightSum a C ≤ (K/4)*L := by
  let F (z : Σ _ : ℕ, ℕ) := C.filter fun D =>
    pair z ⊆ D ∧ B (P ∪ pair z) (D \ pair z)
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.pairs hp) hl)
  apply attach (F := F)
  · intro D hd
    obtain ⟨i,hi,j,hj,hne,he,hh⟩ := hs D hd
    exact ⟨⟨i,j⟩,mem_sigma.mpr ⟨(hb _ hd).1 hi,mem_filter.mpr ⟨(hb _ hd).1 hj,hne,he⟩⟩,
      mem_filter.mpr ⟨hd,insert_subset hi (singleton_subset_iff.mpr hj),hh⟩⟩
  · intro z _ D hd
    exact (mem_filter.mp hd).2.1
  · intro z _
    have hh := (hb.subset (show F z ⊆ C from filter_subset _ _)).drop
      (show (pair z).Nonempty from insert_nonempty _ _) (fun _ hd => (mem_filter.mp hd).2.1)
    apply ih _ ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_insert_le _ _).trans (by simp)) _)) _ hh
    intro Z hz
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hd).2.2

lemma Size.reachable (h : Size a N σ K) (hp : P.card+2*k ≤ 30)
    (hb : Batch P N k C) : weightSum a C ≤ K^k := by
  have he (E : Finset V) (hx : ∀ D ∈ E, D = ∅) : weightSum a E ≤ 1 := by
    have hh : E ⊆ {∅} := fun _ hd => mem_singleton.mpr (hx _ hd)
    apply (sum_le_sum_of_subset_of_nonneg hh (f := wt a) (fun _ _ _ => wt_pos a _)).trans
    simp [wt]
  induction k generalizing P C with
  | zero =>
    rw [pow_zero]
    exact he _ (fun _ hd => card_eq_zero.mp (Nat.eq_zero_of_le_zero (hb _ hd).2.2))
  | succ k ih =>
    let C₀ := C.filter fun D => D = ∅
    let C₁ := C.filter (Singled P)
    let C₂ := C.filter (PairMove P)
    have h₀ : weightSum a C₀ ≤ 1 := he _ fun _ hd => (mem_filter.mp hd).2
    have hu : ∀ Q : V, Q.card ≤ P.card+2 → ∀ E, Batch Q N k E → weightSum a E ≤ K^k :=
      fun Q hq _ he => ih (P := Q) (by omega) he
    have hk := h.kp
    have h₁ := single_price h (by omega : P.card ≤ 30)
      (hb.subset (show C₁ ⊆ C from filter_subset _ _))
      (fun _ hd => (mem_filter.mp hd).2) hu (by positivity)
    have h₂ : weightSum a C₂ ≤ K/4 * K^k := by
      apply pair_price (B := fun _ _ => True) h (by omega) (hb.subset (filter_subset _ _))
        _ (fun Q hq E he _ => hu Q hq E he) (by positivity)
      intro D hd
      obtain ⟨i,hi,j,hj,hne,hh⟩ := (mem_filter.mp hd).2
      exact ⟨i,hi,j,hj,hne,hh,trivial⟩
    have hh : weightSum a C ≤ weightSum a C₀ + weightSum a (C₁ ∪ C₂) := by
      apply split_le
      intro D hd
      rcases D.eq_empty_or_nonempty with hD | hD
      · exact Or.inl (mem_filter.mpr ⟨hd,hD⟩)
      obtain ⟨i,hi,hi' | hi'⟩ := (hb D hd).2.1.first hD
      · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨hd,i,hi,hi'⟩))
      · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨hd,i,hi,hi'⟩))
    have hr := split_le (C := C₁ ∪ C₂) (E := C₁) (F := C₂) a (fun _ hd => mem_union.mp hd)
    apply (hh.trans (add_le_add h₀ (hr.trans (add_le_add h₁ h₂)))).trans
    rw [pow_succ]
    have hb' : (K/4)*σ*K^k ≤ K/4*K^k :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h.small) (by positivity)
    linarith only [hb',one_le_pow₀ h.one (n := k),
      mul_le_mul_of_nonneg_left h.large (pow_nonneg hk.le k)]

lemma Size.scorched (h : Size a N σ K) (hp : P.card ≤ 18)
    (hb : Batch P N 6 C) (he : ∀ D ∈ C, Burn P D) :
    weightSum a C ≤ σ*K^6 := by
  let C₁ := C.filter (Singled P)
  let C₂ := C.filter (directed P)
  have hk := h.kp
  have hs := h.pos
  have h₁ : weightSum a C₁ ≤ (K/4)*σ*K^5 := by
    apply single_price (k := 5) h (by omega) (hb.subset (filter_subset _ _))
      (fun _ hd => (mem_filter.mp hd).2) _ (by positivity)
    exact fun _ hq _ he => h.reachable (by omega) he
  have h₂ : weightSum a C₂ ≤ K/4 * ((K/4)*σ*K^4) := by
    apply pair_price (k := 5) (B := Singled) h (by omega) (hb.subset (filter_subset _ _))
      _ _ (by positivity)
    · intro D hd
      obtain ⟨i,hi,j,hj,hne,hh,k,hk,hk₁,hk₂,hk₃⟩ := (mem_filter.mp hd).2
      exact ⟨i,hi,j,hj,hne,hh,k,mem_sdiff.mpr ⟨hk,by simp [hk₁,hk₂]⟩,hk₃⟩
    · intro Q hq E hh hg
      exact single_price (k := 4) h (by omega) hh hg (fun _ hq' _ he =>
        h.reachable (by omega) he) (by positivity)
  have hh : weightSum a C ≤ weightSum a C₁ + weightSum a C₂ := by
    apply split_le
    intro D hd
    exact (he _ hd).imp (fun hs => mem_filter.mpr ⟨hd,hs⟩) (fun hs => mem_filter.mpr ⟨hd,hs⟩)
  apply (hh.trans (add_le_add h₁ h₂)).trans
  linarith only [show 0 ≤ σ*K^6 by positivity]

end Erdos749.Moment.Sextet
