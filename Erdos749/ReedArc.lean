import Erdos749.ReedSieve

/-! A multiplicative array of targets gives a sparse graph even when the
array is asymmetric. The graph sees ordered products up to loops and a
factor of two. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

open Draw

variable {I K : Type*} [Field K]

abbrev Vertex (I K : Type*) := I × K

def base (K : Type*) [Field K] [Fintype K] (A : Finset I) : Finset (Vertex I K) :=
  A ×ˢ univ.erase 0

def arrows (T : Finset (Vertex I K)) (z : I → I → K) :=
  (T ×ˢ T).filter fun a => a.1.2 * a.2.2 = z a.1.1 a.2.1

def castNet (T : Finset (Vertex I K)) (z : I → I → K) : Net (Vertex I K) :=
  ((arrows T z).filter fun a => a.1 ≠ a.2).image fun a => {a.1,a.2}

variable {A : Finset I} {T S : Finset (Vertex I K)} {z : I → I → K}

@[simp] theorem mem_base [Fintype K] {x : Vertex I K} :
    x ∈ base K A ↔ x.1 ∈ A ∧ x.2 ≠ 0 := by
  simp [base]

theorem card_base [Fintype K] (A : Finset I) :
    #(base K A) = #A * (Fintype.card K - 1) := by
  rw [base,card_product,card_erase_of_mem (mem_univ _),card_univ]

@[simp] theorem mem_arrows {x y : Vertex I K} :
    (x,y) ∈ arrows T z ↔ x ∈ T ∧ y ∈ T ∧ x.2 * y.2 = z x.1 y.1 := by
  simp [arrows,and_assoc]

theorem mem_castNet {e : Finset (Vertex I K)} :
    e ∈ castNet T z ↔ ∃ x ∈ T, ∃ y ∈ T, x.2 * y.2 = z x.1 y.1 ∧ x ≠ y ∧ {x,y} = e := by
  simp [castNet, and_assoc]

omit [Field K] in
lemma ends {x y : Vertex I K} (hx : x ∈ T) (hy : y ∈ T) :
    ({x,y} : Finset _) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hy)

lemma arc_fair [Fintype K] (A : Finset I) (z : I → I → K) :
    Fair (base K A) (2 * #A) (castNet (base K A) z) := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨x,hx,y,hy,_,_,rfl⟩ := mem_castNet.mp he
    exact ends hx hy
  · intro e he
    obtain ⟨x,_,y,_,_,hn,rfl⟩ := mem_castNet.mp he
    exact card_pair hn
  · intro x hx
    have h₀ := (mem_base.mp hx).2
    let l (i : I) := ({x,(i,z x.1 i / x.2)} : Finset _)
    let r (i : I) := ({x,(i,z i x.1 / x.2)} : Finset _)
    have h : atPoint (castNet (base K A) z) x ⊆ A.image l ∪ A.image r := by
      intro e he
      obtain ⟨he,hx'⟩ := mem_atPoint.mp he
      obtain ⟨a,ha,b,hb,hp,_,rfl⟩ := mem_castNet.mp he
      simp only [mem_insert,mem_singleton] at hx'
      rcases hx' with rfl|rfl
      · refine mem_union_left _ (mem_image.mpr ⟨b.1,(mem_base.mp hb).1,?_⟩)
        simp [l,← hp,h₀]
      · refine mem_union_right _ (mem_image.mpr ⟨a.1,(mem_base.mp ha).1,?_⟩)
        rw [pair_comm a]
        simp [r,← hp,h₀]
    rw [two_mul]
    exact (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))

omit [Field K] in
lemma pair_support {a b c d : Vertex I K} (he : ({a,b} : Finset _) = {c,d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hh := congrArg (fun s : Finset (Vertex I K) => (s : Set (Vertex I K))) he
  simpa only [coe_insert,coe_singleton,Set.pair_eq_pair_iff] using hh

lemma arc_price [Fintype K] (hs : S ⊆ base K A) (z : I → I → K) :
    #(arrows S z) ≤ 2 * #(live (castNet (base K A) z) S) + 2 * #A := by
  rw [← card_filter_add_card_filter_not (s:=arrows S z) fun a => a.1 ≠ a.2]
  apply Nat.add_le_add
  · refine card_le_mul_card_image_of_maps_to (f:=fun a => {a.1,a.2}) ?_ _ ?_
    · rintro ⟨x,y⟩ h
      obtain ⟨ha,hn⟩ := mem_filter.mp h
      obtain ⟨hx,hy,hz⟩ := mem_arrows.mp ha
      exact mem_live.mpr ⟨mem_castNet.mpr ⟨x,hs hx,y,hs hy,hz,hn,rfl⟩,ends hx hy⟩
    · intro e he
      obtain ⟨x,_,y,_,_,_,rfl⟩ := mem_castNet.mp (mem_live.mp he).1
      refine le_trans (card_le_card (t:={(x,y),(y,x)}) ?_) card_le_two
      rintro ⟨a,b⟩ ha
      simp only [mem_insert,mem_singleton,Prod.mk.injEq]
      exact pair_support (mem_filter.mp ha).2
  · refine card_le_mul_card_image_of_maps_to (f:=fun a => a.1.1) ?_ _ ?_
    · rintro ⟨a,b⟩ ha
      exact (mem_base.mp (hs (mem_arrows.mp (mem_filter.mp ha).1).1)).1
    · intro i _
      let B := ((arrows S z).filter fun a => ¬a.1 ≠ a.2).filter fun a => a.1.1 = i
      have hh : ∀ a ∈ B, a.1 = a.2 ∧ a.1.1 = i ∧ a.1.2 ^ 2 = z i i := by
        rintro ⟨x,y⟩ h
        obtain ⟨h,hx⟩ := mem_filter.mp h
        obtain ⟨h,hh⟩ := mem_filter.mp h
        have hxy : x = y := not_not.mp hh
        obtain ⟨_,_,hz⟩ := mem_arrows.mp h
        simp only at hx
        rw [← hxy,hx] at hz
        exact ⟨hxy,hx,by simpa only [pow_two] using hz⟩
      change #B ≤ _
      by_cases hn : B.Nonempty
      · obtain ⟨a,ha⟩ := hn
        let x : Vertex I K := (i,-a.1.2)
        refine le_trans (card_le_card (t:={a,(x,x)}) ?_) card_le_two
        intro b hb
        obtain ⟨h₁,h₂,h₃⟩ := hh _ ha
        obtain ⟨h₄,h₅,h₆⟩ := hh _ hb
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h₆.trans h₃.symm) with h|h
        · have e := Prod.ext (h₅.trans h₂.symm) h
          exact mem_insert.mpr (.inl (Prod.ext e (h₄.symm.trans (e.trans h₁))))
        · have e : b.1 = x := Prod.ext h₅ h
          exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext e (h₄.symm.trans e)))
      · simp [not_nonempty_iff_eq_empty.mp hn]

end Erdos749.Reed
