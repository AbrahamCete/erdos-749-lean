import Erdos749.DuneStair

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Dune
open Trellis Trident
open Beacon (wing wing_sub wings wing_size slice slice_sub slice_size code_size code_ship
  garage mass_bound factor Mark pencil)
open Function
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Real (log)
open Canyon (low)
variable {Q : Type} [Fintype Q] [NeZero N] [NeZero R]
  {D : Finset (ZMod R)} {C H : ℕ} {b B : ℝ} {A : Finset (Finset (ZMod N))}

structure Register (A : Finset (Finset (ZMod N))) (D : Finset (ZMod R))
    (Q : Type) (K : ℕ) where
  X : Q → Finset (ZMod N)
  Y : Q → ZMod N → Finset (ZMod R)
  listed : ∀ q, X q ∈ A
  roof : ∀ q x, x ∈ X q → Bound D (Y q x) K

namespace Register
variable (L : Register A D Q K)

def pack : Program A (Q × ZMod (N*R)) Unit (ZMod R) where
  test := fun t _ => L.X t.1
  goal := fun t _ => low N R t.2
  mask := fun t _ => curtain (L.X t.1) (L.Y t.1) D (Canyon.high N R t.2)
  count := fun _ _ => 2*K
  listed := fun t _ => L.listed t.1
  limited := fun t _ => rule _ _ (L.roof t.1)

omit [Fintype Q] in
theorem load (q : Q) (z : ZMod (N*R)) :
    L.pack.need m (q,z) = (2*K:ℝ)*demand m (L.X q) := by
  simp [pack,Program.need]

omit [Fintype Q] in
lemma bridge (F : ZMod R → Finset (ZMod N)) (q : Q) (z : ZMod (N*R)) :
    mixed (up (L.X q) (L.Y q)) (down F D) z ≤
      L.pack.hitsAt (q,z) (fun _ i => F i) := by
  simpa only [pack,Program.hitsAt,Fintype.sum_unique] using entry (L.X q) (L.Y q) F D z

end Register

omit [NeZero N] [NeZero R] in
lemma twice {X U : Finset (ZMod (N*R))} {a M : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ M)
    (hu : ∀ z, a * mixed X U z ≤ M) :
    ∀ z, a * mixed X (spreadBy (rim N R) U) z ≤ 2*M := by
  intro z
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mixed_spread X U _ z)) ha).trans
  rw [Nat.cast_sum,mul_sum]
  apply (sum_le_sum (s:=rim N R) (fun i _ => hu (z-i))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (rim N R).card ≤ 2 from card_le_two)) hm

/-- An upper digit selected as an arbitrary function of the lower one
can meet a reversed product at a price set by **the small lower radix**,
even when the upper dependence varies in every adversarial profile. -/
theorem Source.transfer (h : Source C H b B) (hm : 100000000 ≤ m) (hl : 4^m ≤ N)
    (hu : N ≤ 4^(m+1)) (ha : Sized m A ∅) (L : Register A D Q K)
    (hr : 1 ≤ r) (ht : log (Fintype.card Q * ((N*R:ℕ):ℝ)) ≤ k*m)
    (hs : ∀ q, ((2*K:ℝ)*demand m (L.X q))^r ≤ (m : ℝ)^(r-1)) :
    ∃ (F : ZMod R → Finset (ZMod N)) (g : Bool → ZMod R → Finset (ZMod N)),
      Mark F g N C H ∧
      ∀ q z, log m * mixed (up (L.X q) (L.Y q)) (lifted F D) z ≤
        2*((b*k+2*B)*r*m) := by
  have hw : log (Fintype.card (Q × ZMod (N*R))) ≤ k*m := by
    simpa only [Fintype.card_prod,Nat.cast_mul,ZMod.card] using ht
  obtain ⟨f,g,hg,hf⟩ := h.rate hm hl hu ha L.pack hr hw (fun t => by
    rcases t with ⟨q,z⟩;rw [L.load];exact hs q)
  have he : 0 ≤ log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have := h.bpos
  have := h.Bpos
  let F (i : ZMod R) := f ((),i)
  refine ⟨F,fun b i => g b ((),i),adapt hg (fun i => ((),i)),
    fun q => twice he (by positivity) ?_⟩
  intro z
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (L.bridge F q z)) he).trans (hf (q,z))

end Erdos749.Dune
