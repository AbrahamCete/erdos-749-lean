import Erdos749.ReefGallery

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

/-- Canonical representatives, with the cap on pairs (not just one projection). -/
def Sits (R : ℕ) (U : Finset ℕ) := ∀ x ∈ U, x < R
def receipts (R : ℕ) (U V : Finset ℕ) (T : ℕ) :=
  (U ×ˢ V).filter (fun x => x.1+x.2 ≡ T [MOD R])
def Calm (R : ℕ) (U V : Finset ℕ) (B : ℕ) := ∀ T, (receipts R U V T).card ≤ B
def Rich (R : ℕ) (U : Finset ℕ) (B : ℕ) := R ≤ U.card^2 * B

variable {U V : Finset ℕ} {x y T : ℕ}

lemma receipts_mem {z : ℕ × ℕ} :
    z ∈ receipts R U V T ↔ (z.1 ∈ U ∧ z.2 ∈ V) ∧ z.1+z.2 ≡ T [MOD R] := by
  simp only [receipts,mem_filter,mem_product]

lemma Calm.weaken (h : Calm R U V B) (h' : B ≤ K) : Calm R U V K :=
  fun T => (h T).trans h'

lemma Calm.swap (h : Calm R U V B) : Calm R V U B := by
  intro T
  apply le_trans _ (h T)
  refine card_le_card_of_injOn Prod.swap ?_ (Prod.swap_injective.injOn)
  intro x hx
  obtain ⟨⟨hx,hy⟩,he⟩ := receipts_mem.mp hx
  exact receipts_mem.mpr ⟨⟨hy,hx⟩,by rw [add_comm] at he; exact he⟩

lemma calm_of_bound [NeZero R] (hu : Sits R U) (hv : Sits R V)
    {X Y : Finset (ZMod R)} (hx : ∀ i ∈ U, (i : ZMod R) ∈ X)
    (hy : ∀ i ∈ V, (i : ZMod R) ∈ Y) (h : Bound X Y B) : Calm R U V B := by
  intro T
  apply le_trans _ (h T)
  refine card_le_card_of_injOn (fun a => (a.1 : ZMod R)) ?_ ?_
  · intro z hz
    obtain ⟨⟨hx',hy'⟩,he⟩ := receipts_mem.mp hz
    apply mem_meet.mpr
    rw [← (ZMod.natCast_eq_natCast_iff ..).mpr he,Nat.cast_add,add_sub_cancel_left]
    exact ⟨hx _ hx',hy _ hy'⟩
  · intro z hz w hw hzw
    obtain ⟨⟨hz,hy⟩,he⟩ := receipts_mem.mp hz
    obtain ⟨⟨hw,hv'⟩,hf⟩ := receipts_mem.mp hw
    have hh := (ZMod.natCast_eq_natCast_iff ..).mp hzw
    exact Prod.ext (hh.eq_of_lt_of_lt (hu _ hz) (hu _ hw))
      ((hh.add_left_cancel (he.trans hf.symm)).eq_of_lt_of_lt (hv _ hy) (hv _ hv'))

namespace Dial
variable (c : Cyclic d R)
def spin (M a : ℕ) := c.w (↑(R / M * a) : ZMod R)
lemma nz (M a : ℕ) : spin c M a ≠ 0 := c.nz _
lemma home (M a : ℕ) : spin c M a ∈ cell 3 d := c.home _
lemma add (M x y : ℕ) : spin c M (x+y) = spin c M x * spin c M y := by
  rw [spin,mul_add,Nat.cast_add,c.add]; rfl

lemma eq_iff (hR : 0 < R) (h : M ∣ R) :
    spin c M x = spin c M y ↔ x ≡ y [MOD M] := by
  have ht := Nat.div_mul_cancel h
  have hp : R / M ≠ 0 := fun he => by rw [he,zero_mul] at ht; omega
  rw [spin,spin,c.inj.eq_iff,ZMod.natCast_eq_natCast_iff]
  constructor
  · intro he; exact Nat.ModEq.mul_left_cancel' hp (by rw [ht]; exact he)
  · intro he
    have hg := he.mul_left' (R/M)
    rwa [ht] at hg

lemma repeat_word (M a x : ℕ) : spin c M (a*x) = (spin c M x)^a := by
  rw [spin,spin,← c.times,nsmul_eq_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]; ring_nf

lemma spin_one [NeZero R] (h : M ∣ R) (x : ℕ) : (spin c M x)^M = 1 := by
  rw [← repeat_word,spin,← mul_assoc,Nat.div_mul_cancel h,Nat.cast_mul,
    ZMod.natCast_self,zero_mul,c.zero]

lemma merge (h : M ∣ N) (hn : N ∣ R) (x : ℕ) :
    spin c N (N / M * x) = spin c M x := by
  rw [spin,spin,← mul_assoc]
  have hp : R / N * (N/M) = R / M := by
    rcases eq_or_ne M 0 with rfl|hm
    · simp
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm)
    rw [mul_assoc,Nat.div_mul_cancel h,Nat.div_mul_cancel hn,Nat.div_mul_cancel (h.trans hn)]
  rw [hp]

end Dial

end Erdos749.Reef
