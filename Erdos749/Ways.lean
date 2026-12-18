import Erdos749.Truncation

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets

/-! Elementary counting interfaces for mixed sums of finite packets. -/

def solutions (D S : Finset ℕ) (n : ℕ) :=
  (D ×ˢ S).filter (fun t => total t = n)

def ways (D S : Finset ℕ) (n : ℕ) := (solutions D S n).card
def support (S : Finset ℕ) := (pairs S).image total

@[simp] lemma mem_solutions {D S : Finset ℕ} {n : ℕ} {t : Pair} :
    t ∈ solutions D S n ↔ (t.1 ∈ D ∧ t.2 ∈ S) ∧ t.1+t.2=n := by
  exact mem_filter.trans (and_congr_left' mem_product)

@[simp] lemma mem_support {S : Finset ℕ} {n : ℕ} :
    n ∈ support S ↔ ∃ a ∈ S, ∃ b ∈ S, a+b=n := by
  constructor
  · intro hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact ⟨p.1,(mem_product.mp hp).1,p.2,(mem_product.mp hp).2,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

lemma support_range {S : Finset ℕ} {Q : ℕ} (h : S ⊆ range Q) :
    support S ⊆ range (2*Q) := by
  intro n hn
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_support.mp hn
  exact mem_range.mpr (by have := mem_range.mp (h ha); have := mem_range.mp (h hb); omega)

lemma ways_eq (S : Finset ℕ) (n : ℕ) : (ways S S n : ℝ) = reps S n := rfl

lemma ways_comm (D S : Finset ℕ) (n : ℕ) : ways D S n = ways S D n := by
  refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro p h
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp h
    exact mem_solutions.mpr ⟨⟨hy,hx⟩,(add_comm _ _).trans he⟩
  · intro p h
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp h
    exact mem_solutions.mpr ⟨⟨hy,hx⟩,(add_comm _ _).trans he⟩

lemma ways_mono {D S D' S' : Finset ℕ} (hD : D ⊆ D') (hS : S ⊆ S') (n : ℕ) :
    ways D S n ≤ ways D' S' n :=
  card_le_card (filter_subset_filter _ (product_subset_product hD hS))

lemma ways_union (D S T : Finset ℕ) (n : ℕ) :
    ways D (S ∪ T) n ≤ ways D S n + ways D T n := by
  apply le_trans _ (card_union_le (solutions D S n) (solutions D T n))
  apply card_le_card
  intro p hp
  obtain ⟨⟨ha,hb⟩,he⟩ := mem_solutions.mp hp
  rcases mem_union.mp hb with hs | ht
  · exact mem_union_left _ (mem_solutions.mpr ⟨⟨ha,hs⟩,he⟩)
  · exact mem_union_right _ (mem_solutions.mpr ⟨⟨ha,ht⟩,he⟩)

lemma ways_union_left (D S T : Finset ℕ) (n : ℕ) :
    ways (D ∪ S) T n ≤ ways D T n + ways S T n := by
  rw [ways_comm, ways_comm D T, ways_comm S T]
  exact ways_union _ _ _ _

lemma ways_biUnion {α : Type*} (D : Finset ℕ) (S : α → Finset ℕ) (I : Finset α) (n : ℕ) :
    ways D (I.biUnion S) n ≤ ∑ j ∈ I, ways D (S j) n := by
  induction I using Finset.induction_on with
  | empty => simp [ways, solutions]
  | @insert j I hj ih =>
    rw [biUnion_insert, sum_insert hj]
    exact (ways_union _ _ _ _).trans (Nat.add_le_add_left ih _)

def translate (S : Finset ℕ) (t : ℕ) := S.image (fun a => a+t)

lemma ways_translate {D S : Finset ℕ} {k : ℕ} (h : ∀ n, ways D S n ≤ k) (t n : ℕ) :
    ways D (translate S t) n ≤ k := by
  apply le_trans _ (h (n-t))
  refine card_le_card_of_injOn (fun p => (p.1,p.2-t)) ?_ ?_
  · intro p hp
    obtain ⟨⟨ha,hb⟩,he⟩ := mem_solutions.mp hp
    obtain ⟨b,hb',he'⟩ := mem_image.mp hb
    exact mem_solutions.mpr ⟨⟨ha, by simpa [← he'] using hb'⟩, by dsimp; omega⟩
  · intro p hp q hq h
    have := (mem_solutions.mp hp).2
    have := (mem_solutions.mp hq).2
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)

lemma ways_translates {D S : Finset ℕ} {k : ℕ} (h : ∀ n, ways D S n ≤ k) (t u n : ℕ) :
    ways (translate D t) (translate S u) n ≤ k := by
  apply ways_translate _ u n
  intro m
  rw [ways_comm]
  exact ways_translate (fun a => (ways_comm _ _ _).le.trans (h a)) t m

end Erdos749.Packets
