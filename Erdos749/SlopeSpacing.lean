import Erdos749.SlopeRate
import Erdos749.DigitAtom

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

/-!
If a rational slope cannot be written with small numerator and
denominator, the sumset of any graph it traces in an integer square is
sparse in at least one of the two projections. Count sums, not points.
-/

def distance (x y : ℕ) := x-y+(y-x)

lemma distance_cast (x y : ℕ) : (distance x y : ℚ) = |(x:ℚ)-y| := by
  rcases le_total x y with h|h
  · rw [distance,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [distance,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

lemma in_bin {x y : ℕ} (hh : 0 < H) (h : x/H = y/H) : distance x y ≤ H := by
  have hx := Nat.mod_add_div x H
  have hy := Nat.mod_add_div y H
  rw [h] at hx
  have := Nat.mod_lt x hh
  have := Nat.mod_lt y hh
  unfold distance
  omega

lemma height_of_pair {x x' y y' : ℕ} (hx : x ≠ x')
    (he : (x:ℚ)-x' = m*((y:ℚ)-y'))
    (hh : (if 1 ≤ |m| then distance x x' else distance y y') ≤ H) :
    small H m := by
  have h : (distance x x':ℚ) = |m| * distance y y' := by
    rw [distance_cast,distance_cast,he,abs_mul]
  have hy : y ≠ y' := by
    rintro rfl
    simp at he
    exact hx (by exact_mod_cast sub_eq_zero.mp he)
  have hx' : 0 < distance x x' := by unfold distance; omega
  have hy' : 0 < distance y y' := by unfold distance; omega
  have hu : distance x x' ≤ H ∧ distance y y' ≤ H := by
    split at hh
    · rename_i h₁
      have hl : (distance y y':ℚ) ≤ distance x x' := by
        rw [h]
        exact le_mul_of_one_le_left (by positivity) h₁
      exact ⟨hh,(Nat.cast_le.mp hl).trans hh⟩
    · rename_i h₁
      have hl : (distance x x':ℚ) ≤ distance y y' := by
        rw [h]
        exact mul_le_of_le_one_left (by positivity) (le_of_not_ge h₁)
      exact ⟨(Nat.cast_le.mp hl).trans hh,hh⟩
  exact ⟨_,_,hx',hy',hu.1,hu.2,(eq_div_iff (by positivity)).mpr h.symm⟩

lemma steep_sums (hh : 0 < H) (hm : ¬small H m) (hs : S ⊆ range N)
    (hy : ∀ x ∈ S, ∃ y < N, (x:ℚ) = m*y + t) : S.card ≤ N/H+1 := by
  choose! f hf he using hy
  let g := fun x => (if 1 ≤ |m| then x else f x)/H
  have ht : S.card ≤ (range (N/H+1)).card := by
    apply card_le_card_of_injOn g
    · intro x hx
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by
        split
        · exact (mem_range.mp (hs hx)).le
        · exact (hf x hx).le))
    intro x hx z hz h
    by_contra hn
    refine hm (height_of_pair (y := f x) (y' := f z) hn ?_ ?_)
    · rw [he x hx,he z hz]
      ring
    · unfold g at h
      split_ifs at * <;> exact in_bin hh h
  simpa using ht

abbrev Line := ℚ × ℚ

def trace (F X : Finset ℕ) (g : Line) :=
  F.filter fun x : ℕ => ∃ y ∈ X, (x:ℚ) = g.1*y+g.2

lemma trace_sums (g : Line) (hf : F ⊆ range N) (hx : X ⊆ range N)
    (hh : 0 < H) (hm : ¬ small H g.1) :
    (support (trace F X g)).card ≤ 2*N/H+1 := by
  refine steep_sums (t := 2*g.2) hh hm
    (support_range ((filter_subset _ _).trans hf)) ?_
  intro n hn
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_support.mp hn
  obtain ⟨y,hy,he⟩ := (mem_filter.mp ha).2
  obtain ⟨z,hz,hg⟩ := (mem_filter.mp hb).2
  exact ⟨y+z,by have := mem_range.mp (hx hy); have := mem_range.mp (hx hz); omega,
    by rw [Nat.cast_add,Nat.cast_add,he,hg]; ring⟩

end Erdos749.Affine
