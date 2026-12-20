import Erdos749.RelayPairs

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Frames
variable (a : Frames) {k l : ℕ} {s : a.Region} {x y u v : a.Label}
    {X : Link}

def possibilities (s : a.Region) (k l : ℕ) (x y : a.Label) (i : Fin a.m) :=
  if i ∈ s then a.options k l i (x i) (y i) else {(0,0)}

def loose (s : a.Region) (k l : ℕ) (X : Link) :=
  (a.labels s k ×ˢ a.labels s l).filter fun z =>
    Aligned l X (a.raw k z.1,a.raw l z.2)

lemma together (hl : l ≤ k) (hx : x ∈ a.labels s k) (hy : y ∈ a.labels s l)
    (hu : u ∈ a.labels s k) (hv : v ∈ a.labels s l)
    (he : Aligned l (a.raw k x,a.raw l y) (a.raw k u,a.raw l v)) (i : Fin a.m) :
    (u i,v i) ∈ a.possibilities s k l x y i := by
  by_cases hi : i ∈ s
  · have hh := a.split_align hl hx hy hu hv he hi
    simp only [possibilities,hi,↓reduceIte]
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨?_,?_⟩,fun j hj => hh _ (hj.trans_le (a.precision l))⟩
    · simpa only [cell,hi,↓reduceIte] using a.valid.mp hu i
    · simpa only [cell,hi,↓reduceIte] using a.valid.mp hv i
  · simp [possibilities,hi,a.outside hu hi,a.outside hv hi]

lemma loose_card (hl : l < k) (hx : x ∈ a.labels s k) (hy : y ∈ a.labels s l) :
    (a.loose s k l (a.raw k x,a.raw l y)).card ≤ 2^(a.e*(k-l)) := by
  let T := a.possibilities s k l x y
  have ht (i : Fin a.m) : (T i).card ≤ 2^(a.e*(a.cycles k i-a.cycles l i)) := by
    by_cases hi : i ∈ s
    · simp only [T,possibilities,hi,↓reduceIte]
      apply a.option_count hl
      · simpa only [cell,hi,↓reduceIte] using a.valid.mp hx i
      · simpa only [cell,hi,↓reduceIte] using a.valid.mp hy i
    · simp only [T,possibilities,hi,↓reduceIte,card_singleton]
      exact Nat.one_le_pow _ 2 (by decide)
  have hc : ∑ i, (a.cycles k i-a.cycles l i) ≤ k-l := by
    have hh : ∑ i, (a.cycles k i-a.cycles l i) + ∑ i, a.cycles l i = a.time k := by
      rw [← sum_add_distrib]
      exact (sum_congr rfl fun i _ => Nat.sub_add_cancel (a.ordered_clock (i := i) hl.le)).trans
        (a.total _)
    rw [show (∑ i, a.cycles l i) = a.time l from a.total _] at hh
    have := a.pace hl.le
    omega
  apply le_trans (b := (Fintype.piFinset T).card)
  · apply card_le_card_of_injOn (fun z i => (z.1 i,z.2 i))
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hu,hv⟩ := mem_product.mp hz
      exact Fintype.mem_piFinset.mpr (a.together hl.le hx hy hu hv he)
    · intro u _ v _ he
      exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun he i))
        (funext fun i => congrArg Prod.snd (congrFun he i))
  · rw [Fintype.card_piFinset]
    apply le_trans (prod_le_prod (fun i (_ : i ∈ (univ : Finset (Fin a.m))) => ht i))
    rw [prod_pow_eq_pow_sum,← mul_sum]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)

lemma word_count (hl : l < k) (hx : X ∈ a.words s k ×ˢ a.words s l) :
    ((a.words s k ×ˢ a.words s l).filter (Aligned l X)).card ≤ 2^(a.e*(k-l)) := by
  rcases X with ⟨x,y⟩
  obtain ⟨hx,hy⟩ := mem_product.mp hx
  obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy₁,rfl⟩ := mem_image.mp hy
  let T := a.loose s k l (a.raw k x,a.raw l y)
  let f (z : a.Label × a.Label) := (a.raw k z.1,a.raw l z.2)
  apply le_trans _ (card_image_le (s := T) (f := f) |>.trans (a.loose_card hl hx₁ hy₁))
  apply card_le_card
  rintro ⟨u,v⟩ hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hu,hv⟩ := mem_product.mp hz
  obtain ⟨u,hu₁,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hv₁,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu₁,hv₁⟩,he⟩,rfl⟩

end Frames

end Erdos749.Relay
