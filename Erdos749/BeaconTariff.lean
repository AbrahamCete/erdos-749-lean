import Erdos749.BeaconOnline

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Beacon
open Trellis Trident
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Real (exp log)
variable {Q S Ω V : Type} [Fintype Q] [Fintype Ω] [Nonempty Ω]
  [AddCommGroup V] {b B : ℝ} {f : Ω → Finset V} {A : Finset (Finset V)}

def tilt (m : ℕ) (D : ℝ) := log (2 + m / D)

lemma tilt_pos (m : ℕ) {D : ℝ} (hd : 0 < D) : 0 < tilt m D :=
  Real.log_pos (by have : 0 ≤ (m : ℝ) / D := by positivity
                   linarith)

lemma tariff {X Y : ℕ → Finset V} {z : ℕ → V} {D E : ℝ}
    (hB : 0 < B) (hd : 0 < D)
    (h : ∑ j ∈ range n, debit m B (X j) (Y j) (z j) (tilt m D) ≤ E)
    (ha : ∑ j ∈ range n, demand m (X j) ≤ D) :
    tilt m D * (∑ j ∈ range n, (mixed (X j) (Y j) (z j) : ℝ)) ≤ E + B*(m+D) := by
  simp only [debit,sum_sub_distrib,← mul_sum] at h
  have he : exp (tilt m D) - 1 = 1 + m/D := by
    rw [tilt,Real.exp_log (by positivity)]
    ring
  rw [he,sub_le_iff_le_add] at h
  apply h.trans
  apply add_le_add_right
  calc
    _ ≤ (1+m/D)*(B*D) := by gcongr
    _ = _ := by field_simp;ring

/-- All profiles obey their chosen aggregate budget. No union bound
over time and no loss proportional to the number of tickets. -/
theorem Meter.limit (h : Meter m f A b B) (hb : 0 < b) (hB : 0 < B)
    (start : S) (step : S → Ω → S) (D : Q → ℝ) (hd : ∀ q, 0 < D q)
    (X : S → Q → Finset V) (z : S → Q → V) (hx : ∀ s q, X s q ∈ A) :
    ∃ (s : ℕ → S) (w : ℕ → Ω), s 0 = start ∧ (∀ i, s (i+1) = step (s i) (w i)) ∧
      ∀ n q, (∑ j ∈ range n, demand m (X (s j) q)) ≤ D q →
        tilt m (D q) * (∑ j ∈ range n, (mixed (X (s j) q) (f (w j)) (z (s j) q) : ℝ))
          ≤ b*log (Fintype.card Q) + B*(m+D q) := by
  obtain ⟨s,w,hs,hs',hw⟩ := h.play hb start step X z (fun _ q => tilt m (D q))
    (fun _ q => (tilt_pos m (hd q)).le) (fun s q _ => hx s q)
  exact ⟨s,w,hs,hs',fun n q =>
    tariff (X:=fun j => X (s j) q) (Y:=fun j => f (w j)) (z:=fun j => z (s j) q)
      hB (hd q) (hw n q)⟩

omit [AddCommGroup V] in
lemma cost_pos (m : ℕ) (X : Finset V) : 0 < demand m X :=
  lt_of_lt_of_le (by positivity) (le_max_left ..)

theorem Meter.pick (h : Meter m f A b B) (hb : 0 < b) (hB : 0 < B)
    (X : Q → Finset V) (z : Q → V) (hx : ∀ q, X q ∈ A) :
    ∃ w, ∀ q, tilt m (demand m (X q)) * mixed (X q) (f w) (z q)
      ≤ b*log (Fintype.card Q) + B*(m+demand m (X q)) := by
  obtain ⟨s,w,_,_,hw⟩ := h.limit hb hB () (fun _ _ => ()) (fun q => demand m (X q))
    (fun q => cost_pos _ _) (fun _ => X) (fun _ => z) (fun _ => hx)
  exact ⟨w 0,fun q => by simpa using hw 1 q (by simp)⟩

end Erdos749.Beacon
