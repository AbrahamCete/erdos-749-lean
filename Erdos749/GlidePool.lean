import Erdos749.GlideMates

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

namespace Plan
variable (a : Plan) {i : Bool} {k l : ℕ} {x y : Link}

def seed (i : Bool) (l : ℕ) :=
  if h : (a.lane l i).Nonempty then h.choose else (0 : Word)

def slot (k l : ℕ) (i : Bool) :=
  if a.Live i k l then a.lane l i else {a.seed i l}

def reset (k l : ℕ) (x : Word) (i : Bool) :=
  if a.Live i k l then take i x else a.seed i l

def replace (k l : ℕ) (x : Link) : Link :=
  (x.1,join (a.reset k l x.2 true,a.reset k l x.2 false))

def pool (k l : ℕ) := a.full k ×ˢ rack (a.slot k l)

lemma seed_mem (hl : a.J ≤ l) (i) : a.seed i l ∈ a.lane l i := by
  have h : (a.lane l i).Nonempty := card_pos.mp (by rw [a.lane_size _ hl]; positivity)
  rw [seed,dite_eq_left h]
  exact h.choose_spec

lemma slot_sub (hl : a.J ≤ l) (i k) : a.slot k l i ⊆ a.lane l i := by
  unfold slot
  split
  · exact Subset.rfl
  · exact singleton_subset_iff.mpr (a.seed_mem hl _)

lemma canonical (hx : x ∈ a.whole k l) : a.replace k l x ∈ a.pool k l := by
  obtain ⟨p,q⟩ := mem_product.mp hx
  have mem (i) : a.reset k l x.2 i ∈ a.slot k l i := by
    unfold reset slot
    split
    · exact a.member q i
    · exact mem_singleton_self _
  exact mem_product.mpr ⟨p,mem_image.mpr ⟨_,mem_product.mpr ⟨mem true,mem false⟩,rfl⟩⟩

lemma sub (hl : a.J ≤ l) (k) : a.pool k l ⊆ a.whole k l := by
  apply product_subset_product Subset.rfl
  exact image_mono join (product_subset_product (a.slot_sub hl _ _) (a.slot_sub hl _ _))

lemma vertical (hx : x ∈ a.whole k l) (hy : y ∈ a.whole k l)
    (he : Aligned l x y) (hu : x.1 = y.1) : x = y := by
  refine Prod.ext hu ?_
  exact aligned_right (a.small (mem_product.mp hx).2) (a.small (mem_product.mp hy).2) he
    (by simp [hu])

lemma replace_low (ht : l < k) (hx : x ∈ a.whole k l) (hy : y ∈ a.whole k l)
    (he : Aligned l x y) : Aligned l (a.replace k l x) (a.replace k l y) := by
  intro t h
  have hx' (z : Link) : (a.replace k l z).2 t = a.reset k l z.2 (lamp t) t := by
    cases e : lamp t <;> simp [replace,join,e]
  rw [hx',hx']
  change x.1 t + _ = y.1 t + _
  unfold reset
  split
  · simpa [take] using he t h
  next hn =>
    have z := a.pin ht hn (a.part hx _) (a.part hy _) (cutting he _)
    have f := congrFun (Prod.mk.inj z).1 t
    simp [take] at f
    rw [f]

lemma slot_size (hl : a.J ≤ l) (i k) : (a.slot k l i).card ≤ 2^a.old i k l := by
  unfold slot old bits
  split
  · rw [a.lane_size _ hl]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  · simp

lemma pool_count (hl : a.J ≤ l) (k) :
    (a.pool k l).card ≤ (a.full k).card * 2^a.past k l := by
  rw [pool,card_product,past,pow_add]
  apply Nat.mul_le_mul_left
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul (a.slot_size hl _ _) (a.slot_size hl _ _)

lemma mates (hl : a.J ≤ l) (ht : l < k) :
    ∀ x ∈ a.pool k l, ((a.pool k l).filter (Aligned l x)).card ≤ 2^a.debt k l :=
  fun _ hx => a.mixed ht (a.sub hl k) hx

end Plan

end Erdos749.Glide
