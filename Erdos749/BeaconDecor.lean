import Erdos749.BeaconStore

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Beacon
open Trellis Trident
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

set_option synthInstance.maxSize 512
set_option exponentiation.threshold 11000

/-- An entire matrix of compatible high-density complete patches. Each
patch contains two beacons, and a sum across opposite beacons has at most
one representation, even across arbitrary, different seeds. -/
structure Mark {V Ω : Type} [AddCommGroup V] (f : Ω → Finset V)
    (g : Bool → Ω → Finset V) (N C J : ℕ) : Prop where
  cover : ∀ w v, Page.Covers (f w) (f v)
  cap : ∀ w v, Bound (f w) (f v) C
  inside : ∀ b w, g b w ⊆ f w
  mass : ∀ b w, N ≤ J*(g b w).card^2
  opposite : ∀ w v, Bound (g false w) (g true v) 1

def factor (c : ℕ) := c*3^5000*(2*2^5000)^2

lemma mass_bound (hp : 9 ≤ p) (hu : N ≤ c*p^5000)
    (ha : (p/2)^2500 ≤ s*(2*2^5000)) : N ≤ factor c * s^2 := by
  calc
    N ≤ c*p^5000 := hu
    _ ≤ c*(3*(p/2))^5000 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = c*3^5000*((p/2)^2500)^2 := by
      rw [mul_pow,mul_assoc,← pow_mul]
    _ ≤ c*3^5000*(s*(2*2^5000))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)
    _ = factor c * s^2 := by rw [mul_pow,mul_comm (s^2),← mul_assoc,factor]

variable [NeZero N] [Fact p.Prime] {U T : Finset (Finset (ZMod N))}

theorem decorated (hp : 9 ≤ p) (hc : 0 < c) (hn : p^5000 ≤ N) (hu : N ≤ c*p^5000)
    (h : Lists p U T) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset (ZMod N))
      (g : Bool → Ω → Finset (ZMod N)),
      Mark f g N (Trident.shifts 5000 c*(Trident.shifts 5000 c*(c*(2*2^5000)*Trident.ceiling))) (factor c) ∧
      ∀ s ∈ U, ∀ t, Light (fun w => (mixed s (f w) t : ℝ))
        ((Trident.shifts 5000 c:ℝ)*(c*((2*2^5000:ℕ):ℝ)*6))
        ((Trident.shifts 5000 c:ℝ)*(c*((2*2^5000:ℕ):ℝ)*(bill * rate p s))) := by
  obtain ⟨R,hR⟩ := garage hn hu
  have hh := h.push R.read
  obtain ⟨L,hL⟩ := Trident.prepare hp hh.ordinary hh.regular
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
  intro s hs t
  exact R.light (by norm_num) hc (by positivity) (above (p:=p) (f:=L.layer) R.read hL hs) t

end Erdos749.Beacon
