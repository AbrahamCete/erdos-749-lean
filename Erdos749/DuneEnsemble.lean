import Erdos749.DuneSupply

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

open Real (log exp)
open Beacon (tilt tilt_pos)
variable {I J Q V Ω : Type} [Fintype I] [Fintype J] [Fintype Q] [Fintype Ω]
  [AddCommGroup V] {b B : ℝ} {f : Ω → Finset V}
  {A : Finset (Finset V)}

def CoversBook (m : ℕ) (f : Ω → Finset V) (b B : ℝ) (A : Finset (Finset V)) : Prop :=
  ∀ s ∈ A, Lace s f b (B*demand m s)

/-- In one column all partial requests must have the same low target,
but the masks can depend on the full profile, column and ticket. -/
structure Program (A : Finset (Finset V)) (Q J I : Type) [Fintype I] where
  test : Q → J → Finset V
  goal : Q → J → V
  mask : Q → J → I → Finset V
  count : Q → J → ℕ
  listed : ∀ q j, test q j ∈ A
  limited : ∀ q j, Stencil (test q j) (mask q j) (count q j)

namespace Program
variable (P : Program A Q J I)

def need (m : ℕ) (q : Q) :=
  ∑ j, (P.count q j:ℝ) * demand m (P.test q j)

def hitsAt (q : Q) (F : J → I → Finset V) :=
  ∑ j, ∑ i, mixed (P.mask q j i) (F j i) (P.goal q j)

omit [Fintype Q] in
lemma lamp (h : CoversBook m f b B A) (q : Q) :
    Light (fun w : J → I → Ω => (P.hitsAt q (fun j i => f (w j i)) : ℝ))
      b (B*P.need m q) := by
  let c (j : J) := (P.count q j:ℝ)*(B*demand m (P.test q j))
  have he : B*P.need m q = ∑ j, c j := by
    rw [need,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [he]
  have hh (j : J) := h _ (P.listed q j) (P.limited q j) (P.goal q j)
  simp only [hitsAt,Nat.cast_sum]
  apply Loom.change_fintype
  exact independent (fun j => traffic (P.mask q j) f (P.goal q j)) c hh

variable [Nonempty Ω]

theorem bargain (h : CoversBook m f b B A) (hb : 0 < b) (hB : 0 < B)
    (D : Q → ℝ) (hd : ∀ q, 0 < D q) (hs : ∀ q, P.need m q ≤ D q) :
    ∃ w : J → I → Ω, ∀ q,
      tilt m (D q) * P.hitsAt q (fun j i => f (w j i)) ≤
        b*log (Fintype.card Q) + B*(m+D q) := by
  obtain ⟨w,hw⟩ := Canyon.simultaneous (fun q (w : J → I → Ω) =>
    (P.hitsAt q (fun j i => f (w j i)) : ℝ)) (fun _ => b) (fun q => B * D q)
    (fun q => tilt m (D q)) (fun _ => hb) (fun q => (tilt_pos m (hd q)).le)
    (fun q => (P.lamp h q).weaken hb (mul_le_mul_of_nonneg_left (hs q) hB.le))
  refine ⟨w,fun q => (hw q).trans_eq ?_⟩
  have hh := hd q
  rw [Beacon.tilt,Real.exp_log (by positivity)]
  field_simp
  ring

end Program

end Erdos749.Dune
