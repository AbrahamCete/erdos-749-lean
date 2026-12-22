import Erdos749.SoundFilm
import Erdos749.CanyonChoice

/-! Conditional exposure of one fresh rotation at every later low
word. One tilt may be used for each old block and target. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

open Real (exp log)
variable {p M S h t w l m C : ℕ} [Fact p.Prime] {T : Finset ℕ}
  {B : Finset (ZMod p)} {U : Finset ℕ} {a : ZMod h}

/-- A fragment of the older history with one required later low word
and one high test. No hypothesis on the old reading in the new place. -/
structure Fragment (B : Finset (ZMod p)) (M S h t w l m C : ℕ)
    (a : ZMod h) (U T : Finset ℕ) : Prop where
  old : ∃ τ : ZMod p, ∀ y ∈ T, y < M*p*w ∧ y ≤ t ∧ (y:ZMod p) - τ ∈ B
  new : ∀ y ∈ T, (t-y) % (M*S) = l ∧ ((t-y:ℕ) : ZMod h) ∈ frame m C a U

theorem Fragment.pruned (G : Fragment B M S h t w l m C a U T)
    (hS : 0 < S) (hh : 0 < h) (hm : m ≤ h) (hc : Nat.Coprime (M*S) h)
    (hn : ((M*(S*h):ℕ) : ZMod p) ≠ 0) (hb : Flat B (M*(S*h)) (S*h)) :
    #T * S * m ≤ 340 * w * #U * #B := by
  obtain ⟨τ,hτ⟩ := G.old
  have hs := screen hS hh hc hn hb τ hτ G.new
  apply Nat.le_of_mul_le_mul_right _ hh
  calc
    _ = #T * (S*h) * m := by ring
    _ ≤ w * #(frame m C a U) * (5 * #B) * m := Nat.mul_le_mul_right _ hs
    _ = (w * (5 * #B)) * (#(frame m C a U) * m) := by ring
    _ ≤ (w * (5 * #B)) * (68 * h * #U) := by
      exact Nat.mul_le_mul_left _ (frame_size hm C a U)
    _ = _ := by ring

variable {K I : Type} [Fintype K] [Fintype I]

def needed (B : Finset (ZMod p)) (T : K → Finset ℕ) (t : ℕ) (s : K → ZMod p) :=
  ∑ x, loadAt B (T x) t (s x)

def tariff (B : Finset (ZMod p)) (T : K → Finset ℕ) :=
  ((∑ x, #(T x) : ℕ) : ℝ) * (#B/p)

lemma lighten (B : Finset (ZMod p)) (T : K → Finset ℕ) (t : ℕ) {c : ℕ}
    (hc : 0 < c) (hb : ∀ x s, loadAt B (T x) t s ≤ c) :
    Trellis.Light (fun s => (needed B T t s : ℝ)) c (tariff B T) := by
  have hl := Trellis.independent (fun x s => (loadAt B (T x) t s : ℝ))
    (fun x => 𝔼 s, (loadAt B (T x) t s : ℝ)) (b:=c)
    (fun x => Trellis.bounded_light (by exact_mod_cast hc)
      (fun s => ⟨Nat.cast_nonneg _,by exact_mod_cast hb x s⟩))
  simpa only [mean_load,← sum_mul,tariff,needed,Nat.cast_sum] using hl

/-- The order of quantifiers is crucial. Select the shifts once
for the whole menu, after the earlier sets and tests are supplied. -/
theorem rotations (B : Finset (ZMod p)) (T : I → K → Finset ℕ) (t : I → ℕ)
    {c : ℕ} (hc : 0 < c) (hb : ∀ i x s, loadAt B (T i x) (t i) s ≤ c)
    (θ : I → ℝ) (ht : ∀ i, 0 ≤ θ i) :
    ∃ s : K → ZMod p, ∀ i, θ i * needed B (T i) (t i) s ≤
      (exp (θ i)-1) * tariff B (T i) + c * log (Fintype.card I) :=
  Canyon.simultaneous (fun i s => (needed B (T i) (t i) s : ℝ)) (fun _ => c)
    (fun i => tariff B (T i)) θ (fun _ => by exact_mod_cast hc)
    ht (fun i => lighten B (T i) (t i) hc (hb i))

end Erdos749.Sound
