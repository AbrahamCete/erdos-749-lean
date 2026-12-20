import Erdos749.CrownLimit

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

/-- A summand of the cap localizer. The empty chip is its constant term. -/
def Chip (n : ℕ) (e : V) := ∀ i ∈ e, i ≤ n ∧ e = {i,n-i}

lemma Chip.small (hc : Chip n e) : e.card ≤ 2 := by
  rcases e.eq_empty_or_nonempty with h|⟨i,hi⟩
  · simp [h]
  rw [(hc _ hi).2]
  exact (card_insert_le _ _).trans (by simp)

def keys (n : ℕ) (X : V) := insert 0 (insert n X)
def stem (n : ℕ) (X e : V) := keys n (X ∪ e)

lemma into (n) (X) : X ⊆ keys n X := (subset_insert _ _).trans (subset_insert _ _)
lemma present (n) (X) : n ∈ values (keys n X) :=
  sum_known (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) (zero_add _)
lemma stem_in (n) (X e) : X ∪ e ⊆ stem n X e := into _ _
lemma extended (n) (X e) : n ∈ values (stem n X e) := present _ _

lemma keys_size (n) (X) : (keys n X).card ≤ X.card + 2 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)

lemma stem_size (hc : Chip n e) (hx : X.card ≤ 5) : (stem n X e).card ≤ 9 := by
  exact (keys_size _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hx hc.small)) 2)

def Fault (n : ℕ) (X e : V) :=
  ¬ e ⊆ X ∧ ∃ i ∈ e, i ∈ book (keys n X)

lemma clean_off (h : ¬ Fault n X e) (hx : ¬ e ⊆ X) (hi : i ∈ e) :
    i ∉ book (keys n X) := fun hu => h ⟨hx,i,hi,hu⟩

lemma Chip.pure (hc : Chip n e) (h : ¬ Fault n X e) (hx : ¬ e ⊆ X) :
    Quint.Even n e ∧ Disjoint e X := by
  refine ⟨⟨?_,?_⟩,disjoint_left.mpr fun i hi hi' =>
    clean_off h hx hi (listed (into _ _ hi'))⟩
  · intro i hi
    exact ⟨(hc _ hi).1,by rw [(hc _ hi).2]; simp⟩
  · intro i hi he
    exact clean_off h hx hi (centre (present _ _) (by omega))

lemma Chip.even (hc : Chip n e) (h : ¬ Fault n X e) : Quint.Even n (e \ X) := by
  by_cases hx : e ⊆ X
  · rw [sdiff_eq_empty_iff_subset.mpr hx]
    exact ⟨by simp [Quint.Sym],by simp⟩
  rw [sdiff_eq_self_of_disjoint (hc.pure h hx).2]
  exact (hc.pure h hx).1

lemma no_burn (hb : ¬ Burn P D) (hx : X ⊆ P) : ¬ Burn X D := by
  rintro (⟨i,hi,hh⟩|⟨i,hi,j,hj,hne,⟨h1,h2⟩,k,hk,h3,h4,h5⟩)
  · exact bare hb hi (book_mono hx hh)
  exact unspent hb hi hj hne ⟨book_mono (insert_subset_insert _ hx) h1,
    book_mono (insert_subset_insert _ hx) h2⟩ hk h3 h4 (book_mono (union_subset_union hx (subset_refl _)) h5)

lemma diff (X Y e : V) : (Y ∪ e) \ (X ∪ e) = Y \ (X ∪ e) := by
  ext; simp; tauto

/-- A fixed chip and a column free of forced singletons. -/
structure Fixed (n : ℕ) (X Y e : V) : Prop where
  left : X.card ≤ 5
  right : Y.card ≤ 5
  chip : Chip n e
  cool : ¬ Burn (stem n X e) (Y \ (X ∪ e))
  linked : Linked (X ∪ e) (Y ∪ e)

structure Clear (n : ℕ) (X Y e : V) : Prop extends Fixed n X Y e where
  fine : ¬ Fault n X e

lemma Fixed.cold (h : Fixed n X Y e) :
    ¬ Burn (X ∪ e) ((Y ∪ e) \ (X ∪ e)) := by
  rw [diff]
  exact no_burn h.cool (stem_in _ _ _)

lemma Fixed.sized (h : Fixed n X Y e) : (X ∪ e).card ≤ 7 :=
  (card_union_le _ _).trans (Nat.add_le_add h.left h.chip.small)

lemma Fixed.known (h : Fixed n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m) :
    m ∈ values (X ∪ e) := by
  have hw : Witness (X ∪ e) Y S m :=
    ⟨hs.inside.trans (by intro i hi; simp only [mem_union] at hi ⊢; tauto),hs.sym,hs.big⟩
  by_contra hm
  have := hw.few hm (no_burn h.cool (stem_in _ _ _)) (h.right.trans (by decide))
  have hy : S \ (X ∪ e) ⊆ Y := fun _ hi =>
    (mem_union.mp (hw.inside (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have := (card_le_card hy).trans h.right
  have := card_sdiff_add_card_inter S (X ∪ e)
  have := hw.big
  omega

end Erdos749.Moment.Halo
