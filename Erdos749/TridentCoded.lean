import Erdos749.TridentCyclic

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


variable [Fact p.Prime]

set_option synthInstance.maxSize 512
set_option exponentiation.threshold 11000


variable {V : Type} [AddCommGroup V] {A B : Finset (Finset V)}

omit [Fact p.Prime] [AddCommGroup V] in
lemma above {W Ω : Type} [AddCommGroup W] [Fintype Ω] {f : Ω → Finset W}
    (R : V → W)
    (h : ∀ s ∈ A.image (fun s => s.image R), ∀ z,
      Light (fun w => (mixed s (f w) z : ℝ)) 6 (bill * rate p s))
    {s : Finset V} (hs : s ∈ A) (z : W) :
    Light (fun w => (mixed (s.image R) (f w) z : ℝ)) 6 (bill * rate p s) := by
  have hh := h _ (mem_image_of_mem _ hs) z
  exact hh.weaken (by norm_num) (mul_le_mul_of_nonneg_left (rate_le R) bill_pos.le)

theorem coded (hp : 9 ≤ p) (hc : 0 < c) (hm : 0 < m)
    (R : Bridge V (House p) c m k) (h : Lists p A B) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset V),
      (∀ w v, Covers (f w) (f v)) ∧
      (∀ w v, Bound (f w) (f v) (k*(k*(c*m*ceiling)))) ∧
      ∀ s ∈ A, ∀ t, Light (fun w => (mixed s (f w) t : ℝ))
        ((k:ℝ)*(c*m*6)) ((k:ℝ)*(c*m*(bill * rate p s))) := by
  have hh := h.push R.read
  obtain ⟨L,hL⟩ := Trident.prepare hp hh.ordinary hh.regular
  refine ⟨Toss p,inferInstance,inferInstance,fun w => R.ship (L.layer w),
    fun w v => R.complete (L.cover w v),fun w v => R.bound (L.bound w v),?_⟩
  intro s hs t
  exact R.light (by norm_num) hc hm (above (p:=p) (f:=L.layer) R.read hL hs) t

variable {N : ℕ} [NeZero N] {U T : Finset (Finset (ZMod N))}

theorem words (hp : 9 ≤ p) (hc : 0 < c) (hn : p^5000 ≤ N) (hu : N ≤ c*p^5000)
    (h : Lists p U T) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset (ZMod N)),
      (∀ w v, Covers (f w) (f v)) ∧
      (∀ w v, Bound (f w) (f v)
        (shifts 5000 c*(shifts 5000 c*(c*(2*2^5000)*ceiling)))) ∧
      ∀ s ∈ U, ∀ t, Light (fun w => (mixed s (f w) t : ℝ))
        ((shifts 5000 c:ℝ)*(c*((2*2^5000:ℕ):ℝ)*6))
        ((shifts 5000 c:ℝ)*(c*((2*2^5000:ℕ):ℝ)*(bill * rate p s))) := by
  obtain ⟨R⟩ := house_bridge hn hu
  exact Trident.coded hp hc (by positivity) R h

end Erdos749.Trident
