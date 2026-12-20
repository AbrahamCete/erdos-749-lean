import Erdos749.GlideProduct

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

namespace Plan
variable (a : Plan) {i : Bool} {k l : ℕ} {x y : Link}

def rivals (i : Bool) (k l : ℕ) (x : Link) := (a.pairs i k l).filter (Aligned l x)

lemma rivals_bound (ht : l ≤ k) (hx : x ∈ a.pairs i k l) :
    (a.rivals i k l x).card ≤ (2*a.spread i k l+1)*2 := by
  obtain ⟨u,hu,rfl⟩ := a.read hx
  let S := (a.keys i k l).filter fun v => Aligned l (a.stamp i k l u) (a.stamp i k l v)
  have he : a.rivals i k l (a.stamp i k l u) ⊆ S.image (a.stamp i k l) := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    obtain ⟨v,hv,rfl⟩ := a.read hy
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩,rfl⟩
  apply le_trans ((card_le_card he).trans card_image_le)
  let t := u.1*u.2
  have hf (v) (hv : v ∈ S) :
      v.1*v.2 ∈ Icc (t-a.spread i k l) (t+a.spread i k l) := by
    obtain ⟨hv,ha⟩ := mem_filter.mp hv
    have := a.near ht hu hv ha
    have := a.near ht hv hu ha.symm
    rw [mem_Icc]
    unfold t
    omega
  apply le_trans (card_le_mul_card_image_of_maps_to hf 2 (fun n _ =>
    a.clock.s.product_cost (Subset.trans (filter_subset _ _) (a.key_sub i k l)) n))
  rw [Nat.card_Icc]
  omega

def toll (i : Bool) (k l : ℕ) := if a.Live i k l then a.cost i k l else 0
def old (i : Bool) (k l : ℕ) := if a.Live i k l then a.bits i l else 0

def debt (k l : ℕ) := a.toll true k l + a.toll false k l
def past (k l : ℕ) := a.old true k l + a.old false k l

lemma price (hl : a.J ≤ l) (ht : l ≤ k) :
    a.past k l + 2*a.debt k l + 32*k ≤ 2*(a.D*(k-l)) ∨
      (∀ i, ¬ a.Live i k l) := by
  unfold past old debt toll
  by_cases p : a.Live true k l
  · left
    by_cases q : a.Live false k l
    · simp only [p,q,ite_true]
      exact a.joint_cost hl ht (by rintro (_|_) <;> assumption)
    · simpa [p,q] using a.single_cost hl ht p
  · by_cases q : a.Live false k l
    · left; simpa [p,q] using a.single_cost hl ht q
    · right; rintro (_|_) <;> assumption

lemma rivals_cost (ht : l < k) (hx : x ∈ a.pairs i k l) :
    (a.rivals i k l x).card ≤ 2^a.toll i k l := by
  unfold toll
  split
  next h =>
    apply (a.rivals_bound ht.le hx).trans
    have := a.spread_pos h
    have := a.spread_cost h
    omega
  next h =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,ha⟩ := mem_filter.mp hu
    obtain ⟨hv,hb⟩ := mem_filter.mp hv
    exact a.pin ht h hu hv (ha.symm.trans hb)

def whole (k l : ℕ) := a.full k ×ˢ a.full l

lemma part (hx : x ∈ a.whole k l) (i : Bool) : cut i x ∈ a.pairs i k l := by
  obtain ⟨p,q⟩ := mem_product.mp hx
  exact mem_product.mpr ⟨a.member p i, a.member q i⟩

lemma product {S : Finset Link} (hs : S ⊆ a.whole k l) (x : Link) :
    (S.filter (Aligned l x)).card ≤
    (a.rivals true k l (cut true x)).card * (a.rivals false k l (cut false x)).card := by
  rw [← card_product, ← card_image_of_injective _ link_inj]
  apply card_le_card
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨hy,ha⟩ := mem_filter.mp hy
  exact mem_product.mpr ⟨mem_filter.mpr ⟨a.part (hs hy) _,cutting ha _⟩,
    mem_filter.mpr ⟨a.part (hs hy) _,cutting ha _⟩⟩

lemma diagonal (hk : a.J ≤ k) (hx : x ∈ a.whole k k) :
    ((a.whole k k).filter (Aligned k x)).card ≤ 4 := by
  have f (i) := a.rivals_bound le_rfl (a.part hx i)
  apply (a.product Subset.rfl x).trans
  have g (i) : (a.rivals i k k (cut i x)).card ≤ 2 := by
    simpa [a.spread_zero (a.quiet i hk)] using f i
  exact Nat.mul_le_mul (g true) (g false)

lemma mixed {S : Finset Link} (ht : l < k) (hs : S ⊆ a.whole k l) (hx : x ∈ S) :
    (S.filter (Aligned l x)).card ≤ 2^a.debt k l := by
  rw [debt,pow_add]
  exact (a.product hs x).trans (Nat.mul_le_mul (a.rivals_cost ht (a.part (hs hx) _))
    (a.rivals_cost ht (a.part (hs hx) _)))

end Plan

end Erdos749.Glide
