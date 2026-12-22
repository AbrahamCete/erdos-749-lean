import Erdos749.DuneRoom
import Erdos749.DuneCarry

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

set_option synthInstance.maxSize 512
set_option exponentiation.threshold 11000

lemma above {V W Ω : Type} [AddCommGroup W] [Fintype Ω] {f : Ω → Finset W}
    {X : Finset (Finset V)} {s : Finset V} (R : V → W)
    (h : ∀ s ∈ X.image (fun v => v.image R), Lace s f 6 (bill * rate p s))
    (hs : s ∈ X) : Lace (s.image R) f 6 (bill * rate p s) :=
  Lace.relax (h _ (mem_image_of_mem _ hs)) (by norm_num)
    (mul_le_mul_of_nonneg_left (rate_le R) bill_pos.le)

variable [NeZero N] [Fact p.Prime] {U T : Finset (Finset (ZMod N))}

theorem decorated (hp : 9 ≤ p) (hc : 0 < c) (hn : p^5000 ≤ N) (hu : N ≤ c*p^5000)
    (h : Lists p U T) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset (ZMod N))
      (g : Bool → Ω → Finset (ZMod N)),
      Mark f g N (Trident.shifts 5000 c*(Trident.shifts 5000 c*(c*(2*2^5000)*Trident.ceiling))) (factor c) ∧
      ∀ s ∈ U, Lace s f
        ((Trident.shifts 5000 c:ℝ)*(c*((2*2^5000:ℕ):ℝ)*6))
        ((Trident.shifts 5000 c:ℝ)*(c*((2*2^5000:ℕ):ℝ)*(c*(bill * rate p s)))) := by
  obtain ⟨R,hR⟩ := garage hn hu
  have hh := h.push R.read
  obtain ⟨L,hL⟩ := room hp hh.ordinary hh.regular
  obtain ⟨a,ha⟩ := pencil L
  let G (e : Bool) (w : Toss p) := slice p 5000 (R.code (wing L a e w))
  refine ⟨Toss p,inferInstance,inferInstance,fun w => R.ship (L.layer w),G,
    ⟨fun w v => R.complete (L.cover w v),fun w v => R.bound (L.bound w v),
    fun e w => (slice_sub ..).trans (code_ship R (wing_sub L ha e w)),?_,
    fun w v => hR _ _ (wings L ha w v)⟩,?_⟩
  · intro e w
    have hh := slice_size p 5000 (R.code (wing L a e w))
    rw [code_size,wing_size] at hh
    exact mass_bound hp hu hh
  intro s hs
  exact Lace.sail (X:=s) (f:=L.layer) (b:=6) (D:=bill*rate p s) R hc (by positivity) (by norm_num)
    (above (p:=p) (f:=L.layer) R.read hL hs)

end Erdos749.Dune
