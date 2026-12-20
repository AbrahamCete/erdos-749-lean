import Erdos749.TridentPrepare

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trident
open Trellis Harbor

open scoped BigOperators
open Function
open Page (Covers)
open Erdos749.Packets.Lift (Slopes slopes_exist two_roots)
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


variable {G Ω : Type} [AddCommGroup G] {s t U : Finset G}

def spreadBy (U s : Finset G) := U.biUnion (Harbor.slide s)

lemma spread_mem {x : G} : x ∈ spreadBy U s ↔ ∃ z ∈ U, x-z ∈ s := by
  simp only [spreadBy,mem_biUnion,mem_slide]

lemma mixed_spread (s t U : Finset G) (x : G) :
    mixed s (spreadBy U t) x ≤ ∑ z ∈ U, mixed s t (x-z) := by
  apply by_cover (Trellis.meet s (spreadBy U t) x) U (fun z => Trellis.meet s t (x-z))
  intro y hy
  obtain ⟨hl,hr⟩ := mem_meet.mp hy
  obtain ⟨z,hz,hh⟩ := spread_mem.mp hr
  exact ⟨z,hz,mem_meet.mpr ⟨hl,by rw [sub_right_comm];exact hh⟩⟩

lemma spread_limit (h : Bound s t k) (U : Finset G) (x : G) : mixed s (spreadBy U t) x ≤ U.card*k :=
  (mixed_spread ..).trans ((sum_le_card_nsmul _ _ k (fun _ _ => h _)).trans (by rw [smul_eq_mul]))

lemma spread_bound (h : Bound s t k) (hu : U.card ≤ m) :
    Bound (spreadBy U s) (spreadBy U t) (m*(m*k)) := by
  intro x
  rw [mixed_symm]
  have hl : Bound (spreadBy U t) s (m*k) := by
    intro z
    rw [mixed_symm]
    exact (spread_limit h U _).trans (Nat.mul_le_mul_right _ hu)
  exact (spread_limit hl U _).trans (Nat.mul_le_mul_right _ hu)

lemma spread_light [Fintype Ω] {f : Ω → Finset G} {b u : ℝ} (hb : 0 < b)
    (hu : U.card ≤ m) (hn : U.Nonempty) (h : ∀ t, Light (fun w => (mixed s (f w) t : ℝ)) b u)
    (x : G) : Light (fun w => (mixed s (spreadBy U (f w)) x : ℝ)) (m*b) (m*u) := by
  rw [← one_mul (m:ℝ)]
  apply Light.cover U hn zero_lt_one hb (by exact_mod_cast hu)
    (fun z w => (mixed s (f w) (x-z) : ℝ)) (fun z _ => h (x-z))
  intro w
  rw [one_mul]
  exact ⟨by positivity,by exact_mod_cast mixed_spread s (f w) U x⟩

lemma spread_basis (h : Covers s t) (hu : 0 ∈ U) :
    Covers (spreadBy U s) (spreadBy U t) := by
  intro z
  obtain ⟨x,hx,y,hy,he⟩ := h z
  exact ⟨x,spread_mem.mpr ⟨0,hu,by simpa⟩,y,spread_mem.mpr ⟨0,hu,by simpa⟩,he⟩

end Erdos749.Trident
