import Erdos749.SoundBallast

/-! Rotating a digit set does not affect the proportion of missed
sums in the high fibre, even when the rotations differ. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}


def marker (e : ℕ) : Tags e :=
  if hv : 0 < Power.width e then {⟨0,hv⟩} else ∅

lemma marker_mem (he : 0 < e) : marker e ∈ names e := by
  have hw : 0 < Power.width e := by unfold Power.width Power.labels; omega
  simp [marker,hw,names,tags]

def rotate (X : Finset ℕ) (m z : ℕ) := X.image (turn m z)

lemma rotate_inside {X : Finset ℕ} (hm : 0 < m) (z : ℕ) :
    rotate X m z ⊆ range m := by
  intro t ht
  obtain ⟨_,_,rfl⟩ := mem_image.mp ht
  exact mem_range.mpr (turn_lt hm ..)

lemma twist_eq (ha : a < m) (hb : b < m) (z w : ℕ) :
    (a+b)+(turn m z a+turn m w b) ≡ z+w [MOD m] := by
  rw [add_add_add_comm]
  exact (turn_back ha _).add (turn_back hb _)

lemma rotate_near {I : Type} {S : WordSet I} {i j : I} (hm : 0 < m)
    (h : Covered S v m i j (amp e)) (z w : ℕ) :
    Near m (rotate (slice S v m i) m z) (rotate (slice S v m j) m w) (Scale.error e) := by
  have ht : #(blanks m (rotate (slice S v m i) m z) (rotate (slice S v m j) m w)) ≤
      #(holes S v m i j) := by
    refine card_le_card_of_injOn (turn m (z+w)) ?_ ?_
    · intro t ht
      obtain ⟨ht,hh⟩ := mem_filter.mp ht
      have h₀ := turn_back (mem_range.mp ht) (z+w)
      refine mem_filter.mpr ⟨mem_range.mpr (turn_lt hm ..),?_⟩
      rintro ⟨a,ha,b,hb,he⟩
      refine hh ⟨_,mem_ways.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb,?_⟩⟩
      rw [add_comm t] at h₀
      exact he.add_left_cancel ((twist_eq (mem_slice.mp ha).1 (mem_slice.mp hb).1 z w).trans h₀.symm)
    · intro x hx y hy he
      have hx' := mem_range.mp (mem_filter.mp hx).1
      have hy' := mem_range.mp (mem_filter.mp hy).1
      have hu := turn_back hx' (z+w)
      rw [he] at hu
      exact tight_eq hx' hy' (Nat.ModEq.add_right_cancel' _ (hu.trans (turn_back hy' _).symm))
  apply (Nat.cast_le.mpr ht).trans
  rw [Scale.error,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  unfold Covered amp at h
  exact_mod_cast h

def hem (S : WordSet (Tags e)) (w : ℕ) :=
  rotate (slice S w (2^w) (marker e)) (2^w) 0

lemma hem_near (g : V.Drawn S) (hw : w < amp e) :
    Near (2^w) (hem S w) (hem S w) (Scale.error e) := by
  have hs := hw.trans V.delay
  have hp := marker_mem (lt_of_lt_of_le (by decide) V.start)
  have hh := g.cover w hs.le _ hp _ hp
  rw [span_partial hs] at hh
  exact rotate_near (Nat.two_pow_pos _) hh 0 0

lemma hem_mem {w' : ℕ} (hx : x ∈ hem S w) (hw : w < w') :
    ∃ b ∈ ink S w' w (marker e), x = turn (2^w) 0 b := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  rw [ink,span_partial hw]
  exact ⟨b,hb,rfl⟩

lemma hem_small (hx : x ∈ hem S w) : x < 2^w :=
  mem_range.mp (rotate_inside (Nat.two_pow_pos w) _ hx)

end Erdos749.Sound
