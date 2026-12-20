import Erdos749.HaloEntry

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ}

/-- Bounded linear combinations of summands of the unordered hit count,
with optional constant term and arbitrary deletion of slots. -/
structure Line (n : ℕ) (S : V) (G : Finset V) (c : M) : Prop where
  shape : ∀ e ∈ G, Chip n e
  inside : ∀ e ∈ G, e ⊆ S
  price : ∀ e ∈ G, |c e| ≤ 4

def panel (G : Finset V) (c : M) : M := ∑ e ∈ G, c e • Marked.test e
def pairsAt (n : ℕ) := (slots n).image (fun i => ({i,n-i} : V))

lemma Chip.either (hc : Chip n e) :
    e = ∅ ∨ e = {n/2} ∨ e ∈ pairsAt n := by
  rcases e.eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact Or.inl h
  obtain ⟨hl,he⟩ := hc i hi
  rw [he]
  refine Or.inr ?_
  rcases lt_trichotomy i (n-i) with h|h|h
  · exact Or.inr (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
  · left; simp [show n-i=i by omega,show n/2=i by omega]
  exact Or.inr (mem_image.mpr ⟨n-i,mem_range.mpr (by omega),by
    rw [show n-(n-i) = i by omega,pair_comm]⟩)

lemma Line.mass (h : Capacity a N σ ρ K Ω) (hl : Line n S G c) :
    weightSum a G ≤ 4 := by
  have hp : weightSum a (pairsAt n) ≤ 2 := by
    apply (sum_image_le_of_nonneg (fun _ _ => wt_pos a _)).trans
    apply le_trans _ (h.conv n)
    refine sum_le_sum fun i hi => ?_
    have he : i < (n+1)/2 := mem_range.mp hi
    rw [wt,prod_insert (by simp;omega),prod_singleton,Coin.prob]
  have sub : G ⊆ insert ∅ (insert {n/2} (pairsAt n)) := fun e he => by
    rw [mem_insert,mem_insert];exact (hl.shape e he).either
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => wt_pos a _)).trans
  have hi (e : V) (E : Finset V) : weightSum a (insert e E) ≤ 1 + weightSum a E := by
    by_cases h : e ∈ E
    · rw [insert_eq_of_mem h]; linarith
    rw [weightSum,sum_insert h,weightSum]
    exact add_le_add_left (wt_unit _ _) _
  exact (hi _ _).trans ((add_le_add_right ((hi _ _).trans
    (add_le_add_right hp _)) _).trans (by norm_num))

lemma Line.finite (hl : Line n S G c) (h : ∀ e ∈ E, e ∈ G ∧ ∃ i ∈ e, i ∈ U) :
    E.card ≤ U.card := by
  have hh : E ⊆ U.image (fun i => ({i,n-i} : V)) := by
    intro e he
    obtain ⟨hg,i,hi,hu⟩ := h e he
    exact mem_image.mpr ⟨i,hu,((hl.shape _ hg) _ hi).2.symm⟩
  exact (card_le_card hh).trans card_image_le

lemma Line.total (h : Capacity a N σ ρ K Ω) (hl : Line n S G c) (hx : X.card ≤ 5) :
    ∑ e ∈ G, wt a (X ∪ e) ≤ 9 * wt a X := by
  let p := fun e : V => ∃ i ∈ e, i ∈ X
  rw [← sum_filter_add_sum_filter_not G p]
  have hw : (↑(G.filter p).card:ℝ) ≤ 5 := by
    exact_mod_cast (hl.finite (U:=X) (fun _ he => mem_filter.mp he)).trans hx
  calc
    _ ≤ 5 * wt a X + wt a X * weightSum a G := by
      apply add_le_add
      · apply (sum_le_card_nsmul _ _ _ fun _ _ => wt_shrink a subset_union_left).trans
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hw (wt_pos a _)
      rw [weightSum,mul_sum]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun e => ¬ p e) G)
        (fun i _ _ => mul_nonneg (wt_pos a _) (wt_pos a _)))
      refine sum_le_sum fun e he => le_of_eq ?_
      exact prod_union (disjoint_left.mpr fun i hi hi' => (mem_filter.mp he).2 ⟨i,hi',hi⟩)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (hl.mass h) (wt_pos a X)]

lemma Line.error (h : Capacity a N σ ρ K Ω) (hl : Line n S G c) (hx : X.card ≤ 5) :
    ∑ e ∈ G with Fault n X e, wt a (X ∪ e) ≤ 2000000 * (wt a X * ρ) := by
  have hcnt : ((G.filter (Fault n X)).card:ℝ) ≤ 2000000 := by
    have hh := keys_size n X
    exact_mod_cast (hl.finite (E:=G.filter (Fault n X)) (U:=book (keys n X)) (fun e he =>
      ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.2⟩)).trans (book_count (by omega))
  have hw (e) (he : e ∈ G.filter (Fault n X)) : wt a (X ∪ e) ≤ wt a X * ρ := by
    obtain ⟨i,hi,hi'⟩ := not_subset.mp (mem_filter.mp he).2.1
    rw [wt_tail]
    apply mul_le_mul_of_nonneg_left _ (wt_pos a _)
    apply (wt_shrink a (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hi,hi'⟩))).trans
    simpa [wt] using (h.point i).trans h.tiny
  apply (sum_le_card_nsmul _ _ _ hw).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcnt (mul_nonneg (wt_pos a _) h.rp.le)

end Erdos749.Moment.Halo
