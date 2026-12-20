import Erdos749.MosaicWeight

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

open Localize

variable {X Y S T F : V} {n i j R L : ℕ} {a : Coin} {δ σ : ℝ}

def extend (n i : ℕ) (X : V) := X ∪ duo n i
def stable (T X Y : V) := ∀ n ∈ T, hits n X = hits n Y

lemma grow (X : V) (n i) : X ⊆ extend n i X := subset_union_left

lemma size_grow (X : V) (n i) : (extend n i X).card ≤ X.card + 2 :=
  (card_union_le _ _).trans (Nat.add_le_add_left ((card_insert_le _ _).trans (by simp)) _)

lemma in_range (hx : X ⊆ range L) (hn : n < L) (hi : i ∈ slots n) :
    extend n i X ⊆ range L := by
  have := (slot n i).mp hi
  exact union_subset hx (insert_subset (mem_range.mpr (by omega))
    (singleton_subset_iff.mpr (mem_range.mpr (by omega))))

lemma hits_grow (hx : X ⊆ Y) (n) : hits n X ⊆ hits n Y := by
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h₁,hx h₂,hx h₃⟩

lemma hits_grown (hx : X ⊆ Y) (hn : r X n = r Y n) :
    hits n X = hits n Y := by
  have hm : diag n X ≤ diag n Y := by
    unfold diag; split_ifs with h g
    · exact le_rfl
    · exact (g ⟨h.1,hx h.2⟩).elim
    all_goals omega
  apply eq_of_subset_of_card_le (hits_grow hx _)
  rw [r,r,ordered,ordered] at hn
  unfold count at hn
  omega

lemma extend_test (hi : i ∈ slots n) (hx : X ⊆ F) :
    extend n i X ⊆ F ↔ i ∈ hits n F := by
  rw [extend,union_subset_iff]
  simp [duo,hits,insert_subset_iff,hx,hi]

lemma extend_hits (X : V) (hi : i ∈ slots n) :
    hits n (extend n i X) = insert i (hits n X) := by
  have h := (slot n i).mp hi
  ext j
  simp only [hits,mem_filter,extend,mem_union,duo,mem_insert,mem_singleton,slot]
  by_cases e : j = i
  · subst j; tauto
  have he : j < n-j → j ≠ n-i ∧ n-j ≠ i ∧ n-j ≠ n-i := by omega
  grind

lemma extend_count (hi : i ∈ slots n) (hh : i ∉ hits n X) :
    count n (extend n i X) = count n X + 1 := by
  rw [count,count,extend_hits X hi,card_insert_of_notMem hh]

lemma extend_r (hi : i ∈ slots n) (hh : i ∉ hits n X) :
    r (extend n i X) n = r X n + 2 := by
  have h := (slot n i).mp hi
  have hd : diag n (extend n i X) = diag n X := by
    simp only [diag,extend,duo,mem_union,mem_insert,mem_singleton]
    split_ifs <;> first | rfl | omega | grind
  rw [r,r,ordered,ordered,hd,extend_count hi hh]
  omega

lemma extend_wt (a : Coin) (hi : i ∈ slots n) (hu : i ∉ X) (hv : n-i ∉ X) :
    wt a (extend n i X) = wt a X * a.prob n i := by
  have h := (slot n i).mp hi
  have hd : Disjoint X (duo n i) := by simp [duo,hu,hv,disjoint_insert_right]
  rw [wt,extend,prod_union hd]
  simp [wt,duo,Coin.prob,h.ne]

lemma extend_small (h : Sparse a δ σ) (hi : i ∈ slots n) (hu : i ∉ hits n X) :
    wt a (extend n i X) ≤ wt a X * σ := by
  have hs : ¬extend n i X ⊆ X := fun hh => hu ((extend_test hi (subset_refl X)).mp hh)
  obtain ⟨k,hk,hx⟩ := not_subset.mp hs
  have he := Quint.down a (insert_subset hk (grow X n i))
  rw [wt,wt,prod_insert hx,mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left (h.pointwise _) (wt_pos a X))

end Erdos749.Moment.Mosaic
