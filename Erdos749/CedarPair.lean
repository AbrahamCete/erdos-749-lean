import Erdos749.CedarTail

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Translate the surviving product factors so just one product has a zero. -/

variable {A B : Finset ℕ}

def chunk (r : ℕ) (A : Finset ℕ) (t x : ℕ) :=
  ∏ a ∈ A, (r^10*(a-t)+x)

def Flat (i u v : ℕ) :=
  2^i * u ≤ (2^i+1) * v ∧ 2^i * v ≤ (2^i+1) * u

structure Pair (r R : ℕ) (A B : Finset ℕ) (t : ℕ) : Prop where
  left : A ⊆ range r
  right : B ⊆ range r
  mem : t ∈ A
  lt : ∀ a ∈ B, t < a
  close : ∀ x, r^15 ≤ x → Flat R (chunk r A t x) (chunk r B t x)

lemma Pair.lt_range (h : Pair r R A B t) : t < r := mem_range.mp (h.left h.mem)

lemma Match.shift (h : Match r R A B) (hr : 4 ≤ r) (ht : t < r)
    (hu : ∀ a ∈ A \ B, t ≤ a) (hv : ∀ a ∈ B \ A, t ≤ a)
    (hx : r^15 ≤ x) :
    2^R * chunk r (A \ B) t x ≤ (2^R+1) * chunk r (B \ A) t x := by
  let T := r^10
  have hp : 0 < r := by omega
  have h1 : 2*(r+1) ≤ r^2 := by nlinarith
  have h2 : T*t ≤ r^14 := calc
    _ ≤ T*r := Nat.mul_le_mul_left T ht.le
    _ = r^11 := by rfl
    _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
  have h3 : 2*(r+1)*(T*r^2) ≤ r^14 := calc
    _ ≤ r^2 * (r^10*r^2) := Nat.mul_le_mul_right _ h1
    _ = _ := by ring
  have h4 : 2*r^14 ≤ x := by
    refine le_trans ?_ hx
    rw [show 15 = 14+1 by rfl,pow_succ]
    exact (mul_comm ..).le.trans (Nat.mul_le_mul_left _ (by omega))
  let y := x-T*t
  have hy : 2*(r+1)*(T*r^2) ≤ y := by unfold y; omega
  have hy' : 0 < y := by have : 0 < r^14 := by positivity
                         unfold y; omega
  have he (U W : Finset ℕ) (hw : W ⊆ U) (hu' : ∀ a ∈ U \ W, t ≤ a) :
      chunk r (U \ W) t x * value W T y = value U T y := by
    unfold value chunk
    rw [← prod_sdiff hw]
    congr 1
    refine prod_congr rfl fun a ha => ?_
    have he := Nat.mul_le_mul_left T (hu' a ha)
    change T*(a-t)+x = T*a+y
    rw [Nat.mul_sub]; unfold y; omega
  have hau := he A (A ∩ B) inter_subset_left (by simpa using hu)
  have hbu := he B (A ∩ B) inter_subset_right (by simpa using hv)
  rw [sdiff_inter_self_left] at hau
  rw [sdiff_inter_self_right] at hbu
  have hh := h.close hy
  rw [← hau,← hbu,← mul_assoc,← mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_right hh (lt_of_lt_of_le (pow_pos hy' _) (base_le ..))

lemma Match.pair (h : Match r R A B) (hr : 4 ≤ r) (ht : t ∈ A \ B)
    (hu : ∀ a ∈ A \ B, t ≤ a) (hv : ∀ a ∈ B \ A, t ≤ a) :
    Pair r R (A \ B) (B \ A) t := by
  refine ⟨sdiff_subset.trans h.left,sdiff_subset.trans h.right,ht,?_,?_⟩
  · intro a ha
    exact (hv a ha).lt_of_ne (by rintro rfl; exact (mem_sdiff.mp ht).2 (mem_sdiff.mp ha).1)
  · have hl := mem_range.mp (h.left (mem_sdiff.mp ht).1)
    exact fun _ hx => ⟨h.shift hr hl hu hv hx,h.flip.shift hr hl hv hu hx⟩

theorem pairing (hR : 32 ≤ R) : ∃ A B t, Pair (R^4) R A B t := by
  obtain ⟨A,B,h⟩ := matching hR
  have hr : 4 ≤ R^4 := (show 4 ≤ R by omega).trans (Nat.le_self_pow (by decide) _)
  let U := (A \ B) ∪ (B \ A)
  have hn : U.Nonempty := by
    by_cases hab : A ⊆ B
    · exact (sdiff_nonempty.mpr (fun hba => h.ne (Subset.antisymm hab hba))).mono subset_union_right
    · exact (sdiff_nonempty.mpr hab).mono subset_union_left
  let t := U.min' hn
  have hu (a) (ha : a ∈ A \ B) : t ≤ a := U.min'_le a (mem_union_left _ ha)
  have hv (a) (ha : a ∈ B \ A) : t ≤ a := U.min'_le a (mem_union_right _ ha)
  rcases mem_union.mp (U.min'_mem hn) with ht|ht
  · exact ⟨_,_,_,h.pair hr ht hu hv⟩
  · exact ⟨_,_,_,h.flip.pair hr ht hv hu⟩

end Erdos749.Cedar
