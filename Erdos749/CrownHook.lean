import Erdos749.ZenithLimit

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
A hook consists of two anchors and a six-column. Exactly four of the
column points reflect inside the column. The anchors are recovered
from a bounded list determined by that column, even at an infinite horizon.
-/

structure Hook (I Y : V) : Prop where
  two : I.card = 2
  six : Y.card = 6
  dis : Disjoint I Y
  axis : ∃ n, Quint.Sym n (I ∪ Y) ∧ n ∉ values I

lemma Hook.eight (h : Hook I Y) : (I ∪ Y).card = 8 := by
  rw [card_union_of_disjoint h.dis,h.two,h.six]

lemma Hook.witness (h : Hook I Y) (hs : Quint.Sym n (I ∪ Y)) :
    Witness I Y (I ∪ Y) n :=
  ⟨subset_refl _,hs,h.eight.ge⟩

lemma Hook.cross (h : Hook I Y) (hs : Quint.Sym n (I ∪ Y))
    (hn : n ∉ values I) (hi : i ∈ I) : i ≤ n ∧ n-i ∈ Y := by
  have hw := (h.witness hs).outside hn
    (mem_inter.mpr ⟨mem_union_left _ hi,hi⟩)
  exact ⟨(hs _ (mem_union_left _ hi)).1, hw.1⟩

/-- Some internal pair remains even after the two cross pairs are removed. -/
lemma Hook.internal (h : Hook I Y) (hs : Quint.Sym n (I ∪ Y)) : n ∈ values Y := by
  by_contra hn
  have he : Y.card ≤ I.card := by
    refine card_le_card_of_injOn (fun i => n-i) (fun i hi =>
      ((h.witness hs).swap.outside hn (mem_inter.mpr ⟨mem_union_right _ hi,hi⟩)).1) ?_
    intro i hi j hj hij
    have := (hs _ (mem_union_right _ hi)).1
    have := (hs _ (mem_union_right _ hj)).1
    change n-i=n-j at hij
    omega
  have := h.two; have := h.six; omega

def tags (Y : V) := powersetCard 2 (book Y)

lemma Hook.listed (h : Hook I Y) : I ∈ tags Y := by
  obtain ⟨n,hs,hn⟩ := h.axis
  refine mem_powersetCard.mpr ⟨?_,h.two⟩
  intro i hi
  obtain ⟨he,hj⟩ := h.cross hs hn hi
  exact mate (h.internal hs) hj (by omega)

lemma Hook.within (h : Hook I Y) (hy : Y ⊆ range N) : I ⊆ range (2*N+1) := by
  obtain ⟨n,hs,_⟩ := h.axis
  obtain ⟨x,hx,y,hy',he⟩ := mem_image₂.mp (h.internal hs)
  intro i hi
  have := mem_range.mp (hy hx)
  have := mem_range.mp (hy hy')
  have := (hs _ (mem_union_left _ hi)).1
  apply mem_range.mpr
  change x+y=n at he
  omega

lemma tags_count (hy : Y.card ≤ 6) : (tags Y).card ≤ 10^13 := by
  rw [tags,card_powersetCard]
  apply (Nat.choose_le_pow _ _).trans
  exact (Nat.pow_le_pow_left (book_count (by omega)) 2).trans (by decide)

lemma Hook.double (h : Hook I Y) : Zenith.double Y I := by
  obtain ⟨n,hs,hn⟩ := h.axis
  refine reverse_double (h.witness hs) hn ?_ h.six.le
  exact (card_le_card inter_subset_right).trans h.two.le

lemma Hook.visible (h : Hook I Y) (hp : I ⊆ P) : Visible P Y := by
  obtain ⟨n,hs,_⟩ := h.axis
  exact fun _ hi => ⟨_,_,mem_union_right _ hi,
    ⟨union_subset_union hp (subset_refl Y),hs,h.eight.ge⟩⟩

lemma Hook.recover (h : Hook I Y) (hs : Quint.Sym n (I ∪ Y)) (hn : n ∉ values I)
    (hi : i ∈ I) : ∃ j ∈ Y, j+i=n := by
  obtain ⟨he,hj⟩ := h.cross hs hn hi
  exact ⟨_,hj,by omega⟩

/-- At fixed centre a column cannot have two different sets of anchors. -/
lemma anchors_eq (h : Hook I Y) (g : Hook J Y) (hs : Quint.Sym n (I ∪ Y))
    (ht : Quint.Sym n (J ∪ Y)) (hn : n ∉ values I) : I = J := by
  apply eq_of_subset_of_card_le _ (by rw [h.two,g.two])
  intro i hi
  obtain ⟨j,hj,hij⟩ := h.recover hs hn hi
  have h1 := (ht _ (mem_union_right _ hj)).2
  rw [show n-j=i by omega] at h1
  exact (mem_union.mp h1).resolve_right (disjoint_left.mp h.dis hi)

end Erdos749.Moment.Crown
