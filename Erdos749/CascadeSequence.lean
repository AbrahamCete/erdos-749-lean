import Erdos749.CascadeCode

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

variable {n k l t : ℕ} {R : Row (ambient n)} {X : Book} {s : State} {x : Link}
    {e f j count : ℕ}

def seq (s : State) (R : Row (ambient n)) (X : Book) : Set ℕ :=
  {a | ∃ k, Period s k ∧ ∃ x ∈ X k, a = number R k x}

def value (R : Row (ambient n)) (k l : ℕ) (x : Link) : Pair :=
  (number R k x.1,number R l x.2)

lemma represented {z : Pair} (hz : z ∈ fibers (seq s R X) t) :
    ∃ k l, Period s k ∧ Period s l ∧ l ≤ k ∧
      ∃ x ∈ pairs X k l, number R k x.1 + number R l x.2 = t ∧
      (z = value R k l x ∨ z = (value R k l x).swap) := by
  obtain ⟨he,⟨k,hk,u,hu,ha⟩,l,hl,v,hv,hb⟩ := mem_fibers.mp hz
  rw [ha,hb] at he
  rcases le_total l k with h|h
  · exact ⟨k,l,hk,hl,h, (u,v),mem_product.mpr ⟨hu,hv⟩,he,Or.inl (Prod.ext ha hb)⟩
  · exact ⟨l,k,hl,hk,h, (v,u),mem_product.mpr ⟨hv,hu⟩,(add_comm _ _).trans he,
      Or.inr (Prod.ext ha hb)⟩

lemma cap (h : Stock s R X e n f j count) (hg : count ≤ 2*s.g) (t : ℕ) :
    sumRep (seq s R X) t ≤ 2*s.g := by
  rw [sumRep_eq]
  rcases (fibers (seq s R X) t).eq_empty_or_nonempty with h₀|⟨z,hz⟩
  · simp [h₀]
  obtain ⟨k,l,hk,hl,hle,x,hx,he,_⟩ := represented hz
  let T := (fibre R k l (pairs X k l) x).image (value R k l)
  have hc : T.card ≤ freq R X k l x := card_image_le
  have hm (y) (hy : y ∈ pairs X k l) (hy' : number R k y.1 + number R l y.2 = t) :
      value R k l y ∈ T := by
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,recover hle ?_ ?_ (he.trans hy'.symm)⟩,rfl⟩
    · exact ⟨h.small _ hk _ (mem_product.mp hx).1,h.small _ hl _ (mem_product.mp hx).2⟩
    · exact ⟨h.small _ hk _ (mem_product.mp hy).1,h.small _ hl _ (mem_product.mp hy).2⟩
  have hh (a) (ha : a ∈ fibers (seq s R X) t) :
      ∃ y ∈ pairs X k l, number R k y.1 + number R l y.2 = t ∧
        (a = value R k l y ∨ a = (value R k l y).swap) := by
    obtain ⟨K,L,_,_,h',y,hy,h₁,h₂⟩ := represented ha
    obtain ⟨rfl,rfl⟩ := lengths hle h' (he.trans h₁.symm)
    exact ⟨y,hy,h₁,h₂⟩
  rcases hle.eq_or_lt with rfl|hlt
  · have hs : fibers (seq s R X) t ⊆ T := by
      intro a ha
      obtain ⟨y,hy,hy',rfl|rfl⟩ := hh _ ha
      · exact hm _ hy hy'
      · exact hm y.swap (mem_product.mpr
          ⟨(mem_product.mp hy).2,(mem_product.mp hy).1⟩) ((add_comm _ _).trans hy')
    exact (card_le_card hs).trans ((hc.trans (h.diag _ hk x hx)).trans (by omega))
  · have hs : fibers (seq s R X) t ⊆ T ∪ T.image Prod.swap := by
      intro a ha
      obtain ⟨y,hy,hy',rfl|rfl⟩ := hh _ ha
      · exact mem_union_left _ (hm _ hy hy')
      · exact mem_union_right _ (mem_image_of_mem _ (hm _ hy hy'))
    have ht := hc.trans (h.mixed k l ⟨hl.1,hlt,hk.2⟩ x hx)
    rw [two_mul]
    exact (card_le_card hs).trans
      ((card_union_le _ _).trans (Nat.add_le_add ht (card_image_le.trans ht)))

lemma prefix_size (h : Stock s R X e n f j count) (hk : Period s k) :
    2^((e-f)*k) ≤ (Erdos749.box (seq s R X) (radixFor n ^ k)).card := by
  apply (h.size k hk).trans
  apply card_le_card_of_injOn (number R k)
  · exact fun u hu => Erdos749.mem_box.mpr ⟨number_lt R k u,k,hk,u,hu,rfl⟩
  · intro u hu v hv he
    have hh := recover (R := R) (x := (u,u)) (y := (v,u)) le_rfl
      ⟨h.small _ hk _ hu,h.small _ hk _ hu⟩ ⟨h.small _ hk _ hv,h.small _ hk _ hu⟩
      (congrArg (· + number R k u) he)
    exact (h.small _ hk _ hu).eq (h.small _ hk _ hv)
      (fun i hi => Nat.add_right_cancel (hh.1 i hi))

def scale (n : ℕ) := (first n).R-9
def keep (n k : ℕ) := 2^(scale n*k)

theorem finite_set (n N : ℕ) : ∃ A : Set ℕ, (∀ t, sumRep A t ≤ 2*(n+4)) ∧
    ∀ k ≥ start n, k ≤ N → keep n k ≤ (Erdos749.box A (radix n^k)).card := by
  obtain ⟨R,X,h⟩ := install n N
  exact ⟨_,cap h (by change 8 ≤ 2*(n+4); omega),fun _ h₁ h₂ => prefix_size h ⟨h₁,h₂⟩⟩

end Erdos749.Cascade
