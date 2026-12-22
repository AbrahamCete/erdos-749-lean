import Erdos749.CanyonUniversal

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

/-! There is no cardinality limit on the ticket set. Its role is measured
by the maximum number of tickets requested **at one point**. -/

variable {V W I Ω : Type} [Fintype I] {X : Finset V} {s : I → Finset V}

structure Stencil (X : Finset V) (s : I → Finset V) (K : ℕ) : Prop where
  inside : ∀ i, s i ⊆ X
  overlap : ∀ x ∈ X, ∑ i, tick (x ∈ s i) ≤ K

lemma Stencil.sum (h : Stencil X s K) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i, ∑ x ∈ s i, f x ≤ K * ∑ x ∈ X, f x := by
  have he (i : I) : ∑ x ∈ s i, f x = ∑ x ∈ X, tick (x ∈ s i) * f x := by
    calc
      _ = ∑ x ∈ s i, tick (x ∈ s i) * f x := by
        exact sum_congr rfl fun x hx => by rw [tick_of hx,one_mul]
      _ = _ := sum_subset (h.inside i) fun x _ hx => by rw [tick_not hx,zero_mul]
  simp only [he]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.overlap x hx) (hf x)

lemma Stencil.hit (h : Stencil X s K) (F : V → W) (D : Finset W) :
    ∑ i, hits (s i) F D ≤ K * hits X F D :=
  h.sum (fun x => tick (F x ∈ D)) (fun _ => tick_nonneg _)

lemma Stencil.map (h : Stencil X s K) (F : V → W)
    (hc : ∀ w, (Trellis.cell X F w).card ≤ c) :
    Stencil (X.image F) (fun i => (s i).image F) (c*K) := by
  refine ⟨fun i => image_subset_image (h.inside i),?_⟩
  intro w _
  let Y := Trellis.cell X F w
  have hh (i : I) : tick (w ∈ (s i).image F) ≤ ∑ x ∈ Y, tick (x ∈ s i) := by
    by_cases hw : w ∈ (s i).image F
    · rw [tick_of hw]
      obtain ⟨x,hx,he⟩ := mem_image.mp hw
      have hy : x ∈ Y := mem_cell.mpr ⟨h.inside i hx,he⟩
      exact (tick_of hx).ge.trans (single_le_sum (f:=fun a => tick (a ∈ s i))
        (fun _ _ => tick_nonneg _) hy)
    rw [tick_not hw]
    exact sum_nonneg (fun _ _ => tick_nonneg _)
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [sum_comm]
  apply (sum_le_sum (s:=Y) (fun x hx => h.overlap _ (mem_cell.mp hx).1)).trans
  rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc _)) (by positivity)

variable [AddCommGroup V] [Fintype Ω]

def traffic (s : I → Finset V) (f : Ω → Finset V) (z : V) (w : I → Ω) :=
  ∑ i, (mixed (s i) (f (w i)) z : ℝ)

/-- The optional points of a test can be routed to arbitrarily many
tickets. Pay K in the demand, never in the exponent's scale. -/
def Lace (X : Finset V) (f : Ω → Finset V) (b D : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] {s : I → Finset V} {K : ℕ}, Stencil X s K →
    ∀ z, Light (traffic s f z) b (K*D)

end Erdos749.Dune
