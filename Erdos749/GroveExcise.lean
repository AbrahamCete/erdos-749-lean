import Erdos749.GroveProfile

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! A one-sided edit distance on marks. All estimates are required
only inside the prefix in question, and the replacement set is arbitrary. -/

variable {A B : Set ℕ}

def debit (A B : Set ℕ) (M : ℕ) := (box (A \ B) M).card * (box A M).card

lemma missing_le (A B : Set ℕ) (M : ℕ) :
    (box (B+B)ᶜ M).card ≤ (box (A+A)ᶜ M).card + debit A B M := by
  let f (z : ℕ × ℕ) := z.1+z.2
  have h : box (B+B)ᶜ M ⊆ box (A+A)ᶜ M ∪ ((box (A \ B) M) ×ˢ box A M).image f := by
    intro t ht
    obtain ⟨hl,hh⟩ := mem_box.mp ht
    by_cases hs : t ∈ A+A
    · apply mem_union_right
      obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hs
      by_cases hb : x ∈ B
      · have : y ∉ B := fun hy' => hh (Set.mem_add.mpr ⟨x,hb,y,hy',rfl⟩)
        exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨mem_box.mpr ⟨by dsimp; omega,hy,this⟩,
          mem_box.mpr ⟨by dsimp; omega,hx⟩⟩,add_comm _ _⟩
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_box.mpr ⟨by dsimp; omega,hx,hb⟩,
        mem_box.mpr ⟨by dsimp; omega,hy⟩⟩,rfl⟩
    exact mem_union_left _ (mem_box.mpr ⟨hl,hs⟩)
  apply (card_le_card h).trans
  apply (card_union_le ..).trans
  exact Nat.add_le_add_left (card_image_le.trans (card_product ..).le) _

lemma cost_below (h : ∀ t < 2*N, sumRep A t ≤ C)
    (hd : ∀ M, T ≤ M → M ≤ N → k*(box (A+A)ᶜ M).card ≤ M) :
    cost k N ≤ C+2*T := by
  let B := FiniteTest.pad T A
  refine cost_le.mpr ⟨box B N,box_range _ _,?_,?_⟩
  · intro t
    by_cases ht : t < 2*N
    · have hsub : box B N ⊆ box B (2*N) := fun i hi =>
        mem_box.mpr ⟨by have := (mem_box.mp hi).1; omega,(mem_box.mp hi).2⟩
      refine (ways_mono hsub hsub _).trans ?_
      rw [(FiniteTest.clipped B ht).1]
      exact (Keel.pad_bound A T t).trans (Nat.add_le_add_right (h t ht) _)
    have he : solutions (box B N) (box B N) t = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨x,y⟩ hz
      obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hz
      have hh := (mem_box.mp hx).1
      have hh' := (mem_box.mp hy).1
      dsimp only at hh hh' he
      omega
    simp [ways,he]
  intro v hv
  cases v with
  | zero => simp [holes]
  | succ v =>
    rw [(FiniteTest.clipped B (show v < N from hv)).2]
    exact FiniteTest.pad_coverage A (fun h => hd _ h hv)

/-- A finite quantitative obstruction: every set of marks with small cap
must miss a substantial amount of one prefix. No growth assumption on A
is needed. No density or inclusion assumption on B is needed. -/
theorem edit (h : C+2*T < cost k N)
    (hd : ∀ M, T ≤ M → M ≤ N → 2*k*(box (A+A)ᶜ M).card ≤ M)
    (hc : ∀ t < 2*N, sumRep B t ≤ C) :
    ∃ M, T ≤ M ∧ M ≤ N ∧ M < 2*k*debit A B M := by
  by_contra! h'
  apply h.not_ge (cost_below hc _)
  intro M hm hn
  have h₁ := hd M hm hn
  have h₂ := h' M hm hn
  have h₃ := Nat.mul_le_mul_left k (missing_le A B M)
  linarith only [h₁,h₂,h₃]

def peak (A : Set ℕ) (N : ℕ) := (range N).sup (sumRep A)

lemma peak_le : peak A N ≤ C ↔ ∀ t < N, sumRep A t ≤ C :=
  by simp [peak,Finset.sup_le_iff]

theorem majorant (hk : 0 < k) (hd : 1-1/(k:ℝ) < (A+A).lowerDensity) :
    ∃ T, ∀ N, cost k N ≤ peak A (2*N)+2*T := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (density_margin hd)
  exact ⟨T,fun _ => cost_below (peak_le.mp le_rfl) fun _ hm _ =>
    (FiniteTest.holes_iff hk _ _).mpr (ht _ hm)⟩

end Erdos749.Grove
