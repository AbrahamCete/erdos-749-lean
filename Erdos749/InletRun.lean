import Erdos749.InletCalendar

/-! Generating the infinite increasing family; the next start
depends on the clock only, not the contents of the old set. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

structure Run (S : ℕ → ℕ) (Z : ℕ → Finset ℕ) : Prop where
  live : ∀ i, Window (epoch (S i)) (S i)
  next : ∀ i, S (i+1) = nextAt (S i)
  old : ∀ i, ∀ z ∈ Z i, z < before (S i) (epoch (S i))
  rises : ∀ i, Extension (epoch (S i)) (S i) (Z i) (Z (i+1))

structure State (d : ℕ) where
  date : ℕ
  old : Finset ℕ
  high : threshold d ≤ date
  room : ∀ y ∈ old, y < before date (epoch date)
  peak : ∀ t, sumRep (↑old) t ≤ budget (epoch date)

lemma launch (hd : 2048 ≤ d) (hs : ∀ e ≥ d, step e) (V : State d) :
    ∃ V' : State d, V'.date = nextAt V.date ∧
      Extension (epoch V.date) V.date V.old V'.old := by
  have hw := epoch_window hd V.high
  obtain ⟨Z,hZ⟩ := hs _ (threshold_le V.high) _ hw _ V.room V.peak
  have hi := advance V.date
  exact ⟨⟨_,Z,V.high.trans hi.le,fun x hx => (hZ.ends _ hx).trans_le (clears hw),
    fun t => (hZ.peak t).trans (budget_mono (epoch_mono hi.le))⟩,rfl,hZ⟩

theorem perpetual : ∃ S Z, Run S Z := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp (renewable.and (eventually_ge_atTop 2048))
  have ho : 2048 ≤ d := (hd d le_rfl).2
  have h : ∀ e ≥ d, step e := fun _ h => (hd _ h).1
  choose f hf using launch ho h
  let V : State d := ⟨threshold d,∅,le_rfl,by simp,by simp⟩
  let U : ℕ → State d := Nat.rec V (fun _ T => f T)
  exact ⟨fun i => (U i).date,fun i => (U i).old,
    fun i => epoch_window ho (U i).high,fun i => (hf (U i)).1,
    fun i => (U i).room,fun i => (hf (U i)).2⟩

end Erdos749.Inlet
