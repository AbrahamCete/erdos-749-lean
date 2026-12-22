import Erdos749.LagoonCost

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

open Reef
open Trellis (Sized demand Light)

variable {X U : Finset ℕ} {Ω : Type} [Fintype Ω] {b B : ℝ} {f : Ω → Finset (ZMod N)}
    {A : Finset (Finset (ZMod N))}

lemma displaced (h : Beacon.Meter m f A b B) (a : ZMod N) :
    Beacon.Meter m (fun w => Harbor.slide (f w) a) A b B := by
  intro s hs t
  have he (w : Ω) : mixed s (Harbor.slide (f w) a) t = mixed s (f w) (t-a) := by
    have hu : Harbor.slide s 0 = s := by ext; simp
    simpa only [hu,zero_add] using Harbor.mixed_shift s (f w) 0 a t
  simpa only [he] using h s hs (t-a)

inductive Request (A : Finset (Finset (ZMod N))) where
  | past (s : A) (z : ZMod N)
  | later (t : ℕ) (u : ZMod N)
  | skip

namespace Request

def bill (m d j : ℕ) : Request A → ℝ
  | .past s _ => demand m s.1
  | .later _ _ => due m d j
  | .skip => 0

def test (X U : Finset ℕ) (F : Finset (ZMod N)) : Request A → ℕ
  | .past s z => mixed s.1 F z
  | .later t u => (found X (stack N (repsNat (Harbor.slide F u)) U) t).card
  | .skip => 0

lemma nonneg (m d j : ℕ) (p : Request A) : 0 ≤ bill m d j p := by
  cases p with
  | past s z => exact (Beacon.cost_pos _ _).le
  | later t u => exact (due_pos ..).le
  | skip => exact le_rfl

theorem single [NeZero N] [Nonempty Ω] (h : Flight m N R v w d j X U)
    (hb : 0 < b) (hB : 0 < B) (hp : Beacon.Meter m f A b B)
    (hl : Beacon.Meter m f (tickets N R X U) b B) (p : Request A) :
    Light (fun z => ((test X U (f z) p : ℕ) : ℝ)) (64*b) (64*(B * bill m d j p)) := by
  cases p with
  | later t u => exact h.relaxed hb hB (displaced hl u) t
  | skip => intro θ _; simp [bill,test]
  | past s z =>
    intro θ hθ
    have H := hp s s.2 z (θ / 64) (by positivity)
    simp only [test,bill]
    simp only [show ∀ x : ℝ, θ*x/(64*b) = (θ/64)*x/b from fun _ => by ring]
    apply H.trans
    apply Real.exp_le_exp.mpr
    rw [show (exp θ-1) * (64 * (B * demand m s.1)) / (64*b) =
      (exp θ-1) * (B * demand m s.1) / b by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith : θ/64 ≤ θ)) _)
      (mul_pos hB (Beacon.cost_pos ..)).le) hb.le

end Request

end Erdos749.Lagoon
