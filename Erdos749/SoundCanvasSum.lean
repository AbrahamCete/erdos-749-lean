import Erdos749.SoundTrack

/-! The sum of the maximal contact bills over the label pairs. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}
variable {S : WordSet I} {C : Finset (Chart I)} {U : Finset (Strip I)}

set_option maxRecDepth 8192

def amended (h d : ℕ) (Z : Chart I) : Chart I := fun i j => Z i j + d*(2^h-1)
def repairs (h : ℕ) (C : Finset (Chart I)) :=
  ((range 3) ×ˢ C).image fun p => amended h p.1 p.2
def boxes (a b : ℕ) := (range a) ×ˢ (range b)

@[simp] lemma mem_boxes {p : ℕ × ℕ} : p ∈ boxes a b ↔ p.1 < a ∧ p.2 < b := by simp [boxes]
lemma card_boxes (a b : ℕ) : #(boxes a b) = a*b := by simp [boxes]

def patch (S : WordSet I) (L : Finset I) (h u t : ℕ) (Z O : Chart I) :=
  (boxes 67 3).biUnion fun p =>
    colour S L u (p.1*span h u) t (amended h p.2 Z) O

lemma patch_mem {r k : ℕ} (hr : r < 67) (hk : k < 3)
    (hi : i ∈ L) (hj : j ∈ L) (hv : v ≤ u)
    {b b' : ℕ} (hx : b ∈ ink S h u i) (hy : b' ∈ ink S h v j)
    (hl : O i j + 8*2^v ≤ b + r*span h u)
    (hh : b + r*span h u < O i j + 65*2^v)
    (hm : b + b' + t ≡ Z i j + k*(2^h-1) [MOD 2^v]) :
    ((u,i,b),(v,j,b')) ∈ patch S L h u t Z O := by
  obtain ⟨hb,hs⟩ := mem_slice.mp hx
  obtain ⟨hb',hs'⟩ := mem_slice.mp hy
  unfold patch
  refine mem_biUnion.mpr ⟨(r,k),mem_boxes.mpr ⟨hr,hk⟩,
    mem_filter.mpr ⟨use_arrow.mpr ⟨mem_plot.mpr ⟨?_,?_,rfl,mem_range.mpr
      (Nat.lt_succ_iff.mpr hv),hl,?_,hm⟩,hs,hs'⟩,hh⟩⟩
  · exact mem_stockade.mpr ⟨le_rfl,hi,hb.trans_le (span_le ..)⟩
  · exact mem_stockade.mpr ⟨hv,hj,hb'.trans_le (span_le ..)⟩
  · simp only
    omega

lemma patch_label {z : Letter I × Letter I} (hz : z ∈ patch S L h u t Z O) :
    z.1.2.1 ∈ L ∧ z.2.2.1 ∈ L := by
  unfold patch at hz
  obtain ⟨_,_,hh⟩ := mem_biUnion.mp hz
  obtain ⟨_,hi,_,_,_,hj,_⟩ := plot_ends (use_arrow.mp (mem_filter.mp hh).1).1
  exact ⟨hi,hj⟩

lemma height_bound (hr : r < 67) (h u : ℕ) : r * span h u < 2^(u+8) := by
  rw [pow_add,mul_comm (2^u)]
  exact (Nat.mul_le_mul_left r (span_le ..)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by norm_num; omega) (Nat.two_pow_pos u))

def linePrice (e : ℕ) := 67 * 3 * (2 * roundPrice e)

theorem Chosen.patch_bound (s : Chosen S L e h C U) (c : Canvas L e h)
    (hu : u ≤ h) (ht : t < 2^(u+8))
    (hz : ∀ k < 3, amended h k Z ∈ C) (ho : ∀ i j, O i j < 2^u) :
    #(patch S L h u t Z O) ≤ linePrice e := by
  unfold patch linePrice
  apply le_trans (card_biUnion_le_card_mul _ _ (2*roundPrice e) ?_)
  · simp only [card_boxes,le_refl]
  rintro ⟨r,k⟩ hp
  obtain ⟨hr,hk⟩ := mem_boxes.mp hp
  exact s.colours c hu (height_bound hr ..) ht (hz _ hk) ho

def stamp (z : Letter I × Letter I) := (z.1.2.1,z.2.2.1)
def swatch (S : WordSet I) (L : Finset I) (h u t : ℕ) (Z O : Chart I) (i j : I) :=
  (patch S L h u t Z O).filter fun z => stamp z = (i,j)

theorem Chosen.swatches (s : Chosen S L e h C U) (c : Canvas L e h)
    (hu : u ≤ h) (ht : t < 2^(u+8))
    (hz : ∀ k < 3, amended h k Z ∈ C) (ho : ∀ i j, O i j < 2^u) :
    ∑ i ∈ L, ∑ j ∈ L, #(swatch S L h u t Z O i j) ≤ linePrice e := by
  rw [← sum_product']
  unfold swatch
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans (s.patch_bound c hu ht hz ho)

lemma partial_size (hv : v ≤ u) (hv' : v < h) (hu : u ≤ h) :
    2^v ≤ span h u := by
  rcases hu.eq_or_lt with rfl|hu
  · rw [span_full]
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hv'
    omega
  · rw [span_partial hu]
    exact Nat.pow_le_pow_right (by decide) hv

end Erdos749.Sound
