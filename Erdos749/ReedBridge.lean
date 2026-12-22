import Erdos749.ReedArc

/-! Every nonzero product request contains a matching. This includes
requests involving the same label twice. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

open Draw

variable {I K : Type*} [Field K] [Fintype K] {A : Finset I} {i j : I} {z : K}

def route (i j : I) (z : K) (x : K) : Finset (Vertex I K) :=
  {(i,x),(j,z/x)}

def lanes (i j : I) (z : K) : Finset K :=
  (univ.erase 0).filter fun x => (i,x) ≠ (j,z/x)

def crossings (i j : I) (z : K) := (lanes i j z).image (route i j z)

lemma lanes_count (i j : I) (z : K) :
    Fintype.card K ≤ #(lanes i j z) + 3 := by
  let B := (univ.erase (0 : K)).filter fun x => ¬(i,x) ≠ (j,z/x)
  have hc : #B ≤ 2 := by
    have hh : ∀ a ∈ B, a ^ 2 = z := by
      intro a ha
      obtain ⟨hn,h⟩ := mem_filter.mp ha
      have he : a = z/a := congrArg Prod.snd (not_not.mp h)
      exact (pow_two a).trans ((eq_div_iff (mem_erase.mp hn).1).mp he)
    by_cases hn : B.Nonempty
    · obtain ⟨a,ha⟩ := hn
      refine le_trans (card_le_card (t:={a,-a}) ?_) card_le_two
      intro b hb
      simp only [mem_insert,mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp ((hh b hb).trans (hh a ha).symm)
    · simp [not_nonempty_iff_eq_empty.mp hn]
  have he : #(lanes i j z) + #B = Fintype.card K - 1 :=
    (card_filter_add_card_filter_not _).trans
      ((card_erase_of_mem (mem_univ _)).trans (by rw [card_univ]))
  omega

lemma route_separate (i j : I) (hz : z ≠ 0) :
    (crossings i j z : Set (Finset (Vertex I K))).PairwiseDisjoint id := by
  intro a ha b hb hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_coe.mp ha)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_coe.mp hb)
  change Disjoint (route i j z x) (route i j z y)
  by_contra he
  obtain ⟨a,he₁,he₂⟩ := not_disjoint_iff.mp he
  apply hn
  simp only [route,mem_insert,mem_singleton] at he₁ he₂
  rcases he₁ with rfl|rfl <;> rcases he₂ with h|h
  · rw [show x = y from congrArg Prod.snd h]
  · have h' : (j,z/x) = (i,y) := by
      obtain ⟨rfl,hx'⟩ := Prod.mk.inj h
      rw [hx', div_div_cancel₀ hz]
    rw [route,h,h',pair_comm,route]
  · have h' : (i,x) = (j,z/y) := by
      obtain ⟨rfl,hy'⟩ := Prod.mk.inj h
      rw [← hy', div_div_cancel₀ hz]
    rw [route,h,h',pair_comm,route]
  · have hx' : z / x = z / y := congrArg Prod.snd h
    have he' : x = y := by simpa [hz] using congrArg (z / ·) hx'
    rw [he']

lemma crossings_count (i j : I) (z : K) :
    #(lanes i j z) ≤ 2 * #(crossings i j z) := by
  refine card_le_mul_card_image_of_maps_to (f:=route i j z) (fun _ hx => mem_image_of_mem _ hx)
    _ ?_
  intro e he
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  refine le_trans (card_le_card (t:={x,z/x}) ?_) card_le_two
  intro y hy
  rcases pair_support (mem_filter.mp hy).2 with hh|hh
  · exact mem_insert.mpr (.inl (congrArg Prod.snd hh.1))
  · exact mem_insert_of_mem (mem_singleton.mpr (congrArg Prod.snd hh.1))

lemma request (hi : i ∈ A) (hj : j ∈ A) (hz : z ≠ 0) :
    Demand (base K A) ((Fintype.card K - 3) / 2) (crossings i j z) := by
  refine ⟨_,(mem_lists _ _).mpr ⟨Subset.rfl,route_separate _ _ hz⟩,?_,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have h₀ := (mem_erase.mp h₁).1
    exact ⟨ends (mem_base.mpr ⟨hi,h₀⟩) (mem_base.mpr ⟨hj,div_ne_zero hz h₀⟩),
      card_pair h₂⟩
  · have := crossings_count i j z
    have := lanes_count i j z
    omega

end Erdos749.Reed
