import Erdos749.TridentSupply
import Erdos749.KeelComplete

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-!
A tile is kept as ordinary nonnegative integers, not canonical residues.
This lets a common translation pass through a cut without a wrap flag
depending on the older scale. The slack in `room` pays for all future
translations, including in an arbitrarily deep tree.
-/

def band (n : ℕ) := Nat.log 2 n

lemma band_mono (h : m ≤ n) : band m ≤ band n := Nat.log_mono_right h

lemma band_le (n : ℕ) : band n ≤ n := Nat.log_le_self _ _

lemma band_lower (h : n ≠ 0) : 2^band n ≤ n := Nat.pow_log_le_self _ h

lemma band_upper (n : ℕ) : n < 2^(band n + 1) := Nat.lt_pow_succ_log_self (by decide) _

/-- All indices in `[kW,(k+1)W)` with `k>0` and dyadic `W` have one band. -/
lemma band_block (hk : k ≠ 0) (hv : v < 2^w) :
    band (k*2^w + v) = band k + w := by
  have hp : k*2^w+v ≠ 0 := by positivity
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hp).mpr
    rw [show (band k+w).succ = band k+1+w by omega,pow_add _ (band k+1)]
    exact lt_of_lt_of_le (by simpa only [add_mul,one_mul] using (Nat.add_lt_add_left hv (k*2^w)) : k*2^w+v < (k+1)*2^w)
      (Nat.mul_le_mul_right _ (band_upper k))
  · apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (band_lower hk)).trans (Nat.le_add_right ..)

def width (i : ℕ) := if i = 0 then 0 else 2^(i-1)

lemma width_fits (v : ℕ) : 4^width (band v) ≤ 2^v := by
  rw [show (4:ℕ) = 2^2 by rfl, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  by_cases hv : band v = 0
  · simp [width,hv]
  have hv' : v ≠ 0 := by intro h; exact hv (by simp [band,h])
  simp only [width,ite_eq_right hv]
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ band v)]
  exact band_lower hv'

lemma width_pays (v : ℕ) : v+1 ≤ 4*(width (band v)+1) := by
  have he := band_upper v
  by_cases hv : band v = 0
  · rw [hv] at he ⊢
    simp [width] at *
    omega
  rw [pow_succ,← Nat.sub_add_cancel (by omega : 1 ≤ band v),pow_succ] at he
  rw [width,ite_eq_right hv]
  omega

structure Tile (C n : ℕ) (S : Finset ℕ) : Prop where
  room : ∀ x ∈ S, x + 4*2^n ≤ 4*4^n
  size : S.card ≤ C*2^n
  self : ∀ t, ways S S t ≤ C
  cover : ∀ t : Word n, ∃ x ∈ S, ∃ y ∈ S, (x:Word n)+y=t

variable {S : Finset ℕ}

lemma Tile.bound (h : Tile C n S) (hx : x ∈ S) : x < 4*4^n := by
  have : 0 < 2^n := by positivity
  have := h.room _ hx
  omega

lemma Tile.mono (h : Tile C n S) (hc : C ≤ D) : Tile D n S :=
  ⟨h.room,h.size.trans (Nat.mul_le_mul_right _ hc),fun t => (h.self t).trans hc,h.cover⟩

lemma atom (hC : 1 ≤ C) : Tile C 0 {0} := by
  refine ⟨by simp,by simpa,fun t => ?_,fun t => ?_⟩
  · exact (card_filter_le _ _).trans (by simpa using hC)
  · refine ⟨0,mem_singleton_self _,0,mem_singleton_self _,?_⟩
    apply ZMod.val_injective
    have ht := ZMod.val_lt t
    simp only [pow_zero] at ht
    simp only [Nat.cast_zero,add_zero,ZMod.val_zero]
    omega

def lifted (n : ℕ) (S : Finset ℕ) :=
  (range 64).biUnion fun i => S.image fun x => x+(i+1)*4^n

@[simp] lemma mem_lifted :
    x ∈ lifted n S ↔ ∃ i < 64, ∃ y ∈ S, y + (i+1)*4^n = x := by
  simp [lifted]

lemma lifted_size (n : ℕ) (S : Finset ℕ) : (lifted n S).card ≤ 64*S.card := by
  unfold lifted
  refine (card_biUnion_le ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ range 64, S.card := sum_le_sum (fun _ _ => card_image_le)
    _ = _ := by simp

lemma Tile.span (h : Tile C n S) (hx : x ∈ lifted n S) : 4^n ≤ x ∧ x < 68*4^n := by
  obtain ⟨i,hi,y,hy,rfl⟩ := mem_lifted.mp hx
  have := h.bound hy
  have hi' := Nat.mul_le_mul_right (4^n) (show i+1 ≤ 64 by omega)
  rw [add_mul,one_mul] at hi' ⊢
  omega

lemma Tile.fill (h : Tile C n S) (hl : 12*4^n ≤ t) (hu : t < 64*4^n) :
    ∃ x ∈ lifted n S, ∃ y ∈ lifted n S, x+y=t := by
  obtain ⟨x,hx,y,hy,he⟩ := h.cover t
  have hxy : x+y < 8*4^n := by have := h.bound hx; have := h.bound hy; omega
  rw [← Nat.cast_add] at he
  have hd : 4^n ∣ t-(x+y) := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_sub (by omega),he,sub_self])
  obtain ⟨k,hk⟩ := hd
  have hp : 0 < 4^n := by positivity
  have hk₁ : 2 ≤ k := by
    by_contra! h'
    have := Nat.mul_le_mul_left (4^n) (show k ≤ 1 by omega)
    omega
  have hk₂ : k < 64 := by
    by_contra! h'
    have := Nat.mul_le_mul_left (4^n) h'
    omega
  refine ⟨_,mem_lifted.mpr ⟨0,by decide,x,hx,rfl⟩,
    _,mem_lifted.mpr ⟨k-2,by omega,y,hy,rfl⟩,?_⟩
  rw [Nat.mul_comm (4^n) k,show k=(k-2+1)+1 by omega,add_mul,one_mul] at hk
  omega

end Erdos749.Fjord
