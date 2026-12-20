import Erdos749.QuintProfile

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

variable {X Y S T : V} {i j n m : ℕ} {a : Coin} {δ ε : ℝ}

lemma unit_weight (a : Coin) (S : V) : wt a S ≤ 1 :=
  prod_le_one₀ (fun _ _ => a.pos _) (fun _ _ => a.bound _)

lemma down (a : Coin) (h : X ⊆ Y) : wt a Y ≤ wt a X := by
  have he : wt a Y = wt a (Y \ X) * wt a X := (prod_sdiff h).symm
  rw [he]
  exact mul_le_of_le_one_left (wt_pos a _) (unit_weight a _)

lemma per_item (a : Coin) (h : i ∈ Y) : wt a Y ≤ a.p i := by
  simpa [wt] using down a (singleton_subset_iff.mpr h)

lemma alive (h : wt a X ≠ 0) (hi : i ∈ X) : a.p i ≠ 0 := by
  intro hn
  exact h (prod_eq_zero hi hn)

def Loose (n : ℕ) (Y : V) := Y.filter fun i => n-i ∉ Y ∨ 2*i = n
def has_mid (n : ℕ) (Y : V) := decide (∃ i ∈ Y, 2*i = n)
def fill (n : ℕ) (X : V) (b : Bool) :=
  ((X.image (fun i => n-i)) \ X) ∪ (if b then {n/2} else ∅)
def free (n : ℕ) (Y : V) := Y \ Loose n Y
def index (n : ℕ) (Y : V) := orbits n (free n Y)

lemma loose_eq (h : Sym n (X ∪ Y)) (hd : Disjoint X Y) :
    Loose n Y = fill n X (has_mid n Y) := by
  ext i
  erw [Loose,fill,mem_filter,mem_union,Finset.mem_sdiff,mem_image]
  constructor
  · rintro ⟨hi,q|q⟩
    · obtain ⟨h₁,h₂⟩ := h _ (mem_union_right _ hi)
      exact Or.inl ⟨⟨_,(mem_union.mp h₂).resolve_right q,Nat.sub_sub_self h₁⟩,
        fun hi' => disjoint_left.mp hd hi' hi⟩
    · have he : has_mid n Y = true := decide_eq_true ⟨i,hi,q⟩
      right
      rw [ite_eq_left he,mem_singleton]; omega
  · rintro (⟨⟨j,hj,rfl⟩,hne⟩|hi)
    · obtain ⟨h₁,h₂⟩ := h _ (mem_union_left _ hj)
      exact ⟨(mem_union.mp h₂).resolve_left hne,Or.inl (by rw [Nat.sub_sub_self h₁]; exact disjoint_left.mp hd hj)⟩
    · split at hi
      next hb =>
        obtain ⟨j,hj,e⟩ := of_decide_eq_true hb
        rw [mem_singleton] at hi
        exact ⟨by rwa [show i = j by omega],Or.inr (by omega)⟩
      · simp at hi

lemma free_even (h : Sym n (X ∪ Y)) : Even n (free n Y) := by
  have m (i) : i ∈ free n Y ↔ i ∈ Y ∧ n-i ∈ Y ∧ 2*i ≠ n := by
    erw [free,Finset.mem_sdiff,Loose,mem_filter]
    tauto
  constructor
  · intro i hi
    obtain ⟨hi,g,e⟩ := (m i).mp hi
    have d := (h i (mem_union_right _ hi)).1
    exact ⟨d,(m _).mpr ⟨g,by rwa [Nat.sub_sub_self d],by omega⟩⟩
  · exact fun i hi => ((m _).mp hi).2.2

lemma pieces (n : ℕ) (Y : V) : Loose n Y ∪ free n Y = Y :=
  union_sdiff_of_subset (filter_subset _ _)

lemma raw_score (h : Sym n (X ∪ Y)) (a : Coin) :
    wt a Y = wt a (Loose n Y) * ∏ j ∈ index n Y, a.prob n j := by
  have hi := (free_even h).describe
  calc
    _ = wt a (Loose n Y) * wt a (free n Y) := by
      conv_lhs => rw [← pieces n Y]
      exact prod_union disjoint_sdiff_self_right
    _ = _ := by
      rw [hi.2]
      exact congrArg (wt a (Loose n Y) * ·) (ends_prod hi.1 _)

lemma index_size (h : Sym n (X ∪ Y)) (hy : Y.card ≤ 5) : (index n Y).card ≤ 2 := by
  have hh := (free_even h).size
  have hu : (free n Y).card ≤ Y.card := card_le_card sdiff_subset
  unfold index
  omega

lemma packed (h : Sym n (X ∪ Y)) (g : Sym n (X ∪ T))
    (hy : Disjoint X Y) (ht : Disjoint X T)
    (e : index n Y = index n T) (f : has_mid n Y = has_mid n T) : Y = T := by
  calc
    Y = fill n X (has_mid n Y) ∪ ends n (index n Y) := by
      rw [← loose_eq h hy, index, ← (free_even h).describe.2,pieces]
    _ = _ := by rw [e,f,← loose_eq g ht, index, ← (free_even g).describe.2,pieces]

lemma pair_price {B : Finset V} (h : ∀ F ∈ B, Core n F) :
    ∑ F ∈ B, wt a F ≤ (a.total n)^2/2 := by
  apply le_trans _ (Octa.second a n)
  unfold Marked.elem
  refine sum_le_sum_of_injOn (orbits n) ?_ ?_ ?_ ?_
  · intro F hF G hG he
    exact (h F hF).1.describe.2.trans ((congrArg (ends n) he).trans (h G hG).1.describe.2.symm)
  · refine image_subset_iff.mpr fun F hF => mem_powersetCard.mpr ⟨(h F hF).1.describe.1,?_⟩
    have := (h F hF).1.size
    have := (h F hF).2
    omega
  · intro F hF
    conv_lhs => rw [(h F hF).1.describe.2]
    exact (ends_prod (h F hF).1.describe.1 a.p).le
  · exact fun _ _ _ => prod_nonneg fun _ _ => a.prob_pos _ _

end Erdos749.Moment.Quint
