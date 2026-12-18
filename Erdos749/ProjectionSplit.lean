import Erdos749.Ways

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

/-!
A high-multiplicity difference gives a lower-cap subfamily. Split its
edges by the parity of the quotient by the difference; within each
class the two ends lie in disjoint sets.
-/

def Cap (F : Finset ℕ) (k : ℕ) := ∀ n : ℕ, ways F F n < 2^(k+1)
def modCount (F : Finset ℕ) (q : ℕ) := (F.image (· % q)).card
def links (F : Finset ℕ) (d j : ℕ) :=
  F.filter fun x => x+d ∈ F ∧ x/d % 2 = j

lemma cap_one (hc : Cap F 0) : F.card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  by_contra he
  have hh : 1 < ways F F (x+y) :=
    one_lt_card.mpr ⟨(x,y),mem_solutions.mpr ⟨⟨hx,hy⟩,rfl⟩,
      (y,x),mem_solutions.mpr ⟨⟨hy,hx⟩,add_comm _ _⟩,fun h => he (congrArg Prod.fst h)⟩
  have ht := hc (x+y)
  norm_num at ht
  omega

lemma mod_mono (h : G ⊆ F) (q : ℕ) : modCount G q ≤ modCount F q :=
  card_le_card (image_mono _ h)

lemma link_flip {d j x y : ℕ} (hd : 0 < d)
    (hx : x ∈ links F d j) (hy : y ∈ links F d j) : x+d ≠ y := by
  rintro rfl
  have h₁ := (mem_filter.mp hx).2.2
  have h₂ := (mem_filter.mp hy).2.2
  rw [Nat.add_div_right _ hd] at h₂
  omega

lemma links_cap (hc : Cap F (k+1)) {d : ℕ} (hd : 0 < d) (j : ℕ) :
    Cap (links F d j) k := by
  let G := links F d j
  let f := fun z : ℕ × Pair =>
    if z.1 = 0 then (z.2.1+d,z.2.2) else (z.2.1,z.2.2+d)
  intro n
  have hh : 2*ways G G n ≤ ways F F (n+d) := by
    rw [ways,← card_range 2, ← card_product]
    refine card_le_card_of_injOn f ?_ ?_
    · intro z hz
      obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp (mem_product.mp hz).2
      obtain ⟨hx,hx',_⟩ := mem_filter.mp hx
      obtain ⟨hy,hy',_⟩ := mem_filter.mp hy
      apply mem_solutions.mpr
      dsimp only [f]
      split
      · exact ⟨⟨hx',hy⟩,by dsimp only; omega⟩
      · exact ⟨⟨hx,hy'⟩,by dsimp only; omega⟩
    · intro z hz w hw he
      have h₁ := mem_range.mp (mem_product.mp hz).1
      have h₂ := mem_range.mp (mem_product.mp hw).1
      have hx := (mem_solutions.mp (mem_product.mp hz).2).1.1
      have hy := (mem_solutions.mp (mem_product.mp hw).2).1.1
      dsimp only [f] at he
      split_ifs at he <;> simp only [Prod.mk.injEq] at he
      · exact Prod.ext (by omega) (Prod.ext (by omega) he.2)
      · exact False.elim (link_flip hd hx hy he.1)
      · exact False.elim (link_flip hd hy hx he.1.symm)
      · exact Prod.ext (by omega) (Prod.ext he.1 (by omega))
  have ht := hh.trans_lt (hc _)
  rw [pow_succ'] at ht
  exact Nat.lt_of_mul_lt_mul_left ht

lemma positive_jump {x y : ℕ} (hq : 0 < q) (hl : x < y) (hu : y < q*T)
    (he : x%q = y%q) : ∃ t ∈ range T, x + q*(t+1) = y := by
  have h₁ := Nat.mod_add_div x q
  have h₂ := Nat.mod_add_div y q
  have hh : x/q < y/q := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    omega
  have hm := (Nat.div_lt_iff_lt_mul hq).mpr (show y < T*q by rwa [mul_comm])
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh
  have h₃ : x/q + (r+1) = y/q := by omega
  rw [hr] at hm
  refine ⟨r,mem_range.mpr ((Nat.le_add_left _ _).trans_lt hm),?_⟩
  have h₄ := congrArg (q * ·) h₃
  rw [mul_add] at h₄
  omega

theorem projection_split (hq : 0 < q) (hf : F ⊆ range (q*T)) (hc : Cap F (k+1))
    (hB : ∀ G ⊆ F, Cap G k → G.card ≤ b) :
    F.card ≤ modCount F q + 2*T*b := by
  let M := F.filter fun x => ∀ y ∈ F, x%q = y%q → y ≤ x
  let R := fun t => links F (q*(t+1)) 0 ∪ links F (q*(t+1)) 1
  have hm : M.card ≤ modCount F q := by
    apply card_le_card_of_injOn (fun x => x % q)
    · exact fun _ hx => mem_image_of_mem _ (mem_filter.mp hx).1
    · intro x hx y hy he
      obtain ⟨hx,h₁⟩ := mem_filter.mp hx
      obtain ⟨hy,h₂⟩ := mem_filter.mp hy
      exact le_antisymm (h₂ x hx he.symm) (h₁ y hy he)
  have he : F ⊆ M ∪ (range T).biUnion R := by
    intro x hx
    by_cases h : x ∈ M
    · exact mem_union_left _ h
    dsimp only [M] at h
    rw [mem_filter,not_and] at h
    specialize h hx
    push Not at h
    obtain ⟨y,hy,h₁,h₂⟩ := h
    obtain ⟨t,ht,ht'⟩ := positive_jump hq h₂ (mem_range.mp (hf hy)) h₁
    refine mem_union_right _ (mem_biUnion.mpr ⟨t,ht,?_⟩)
    simp only [R,mem_union,links,mem_filter,hx,ht',hy,true_and]
    omega
  have hb (t) (_ht : t ∈ range T) : (R t).card ≤ 2*b := by
    have hu (j : ℕ) : (links F (q*(t+1)) j).card ≤ b :=
      hB _ (filter_subset _ _) (links_cap hc (by positivity) j)
    exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add (hu 0) (hu 1))
  have ht := card_biUnion_le_card_mul (range T) R _ hb
  rw [card_range,mul_left_comm] at ht
  have ht' : ((range T).biUnion R).card ≤ 2*T*b := by simpa [mul_assoc] using ht
  exact ((card_le_card he).trans (card_union_le _ _)).trans (Nat.add_le_add hm ht')

end Erdos749.Projection
