import Erdos749.SoundScene

/-! The integer stamps of the levels form one contiguous interval.
They are strictly ordered even though a full level is delayed by a
short suffix. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}

namespace Production
variable {P : Production e R c}


def date (P : Production e R c) (i : ℕ) := (P.G.B i).height + amp e
def stamp (P : Production e R c) (i v : ℕ) := (P.G.B i).height + v

lemma old (P : Production e R c) (hi : i < P.N) :
    (P.row i).B = P.G.B i := by rw [row,P.gate.row_ok hi]; rfl

lemma new (P : Production e R c) (hi : i < P.N) :
    (P.row i).C = P.G.B (i+1) := by rw [row,P.gate.row_ok hi]; rfl

lemma leap (P : Production e R c) (hi : i < P.N) :
    (P.G.B (i+1)).height = (P.G.B i).height + (P.row i).h := by
  rw [row,P.gate.row_ok hi]
  exact (P.G.step i hi).height

lemma mem_levels (hi : i < P.N) : v ∈ (P.row i).levels ↔
    P.date i ≤ P.stamp i v ∧ P.stamp i v < P.date (i+1) := by
  rw [Key.levels,mem_Ico,date,date,stamp,P.leap hi]
  omega

lemma dates (P : Production e R c) (hij : i ≤ j) (hj : j ≤ P.N) :
    P.date i ≤ P.date j := Nat.add_le_add_right (P.G.mono hij hj) _

lemma ordered (hi : i < P.N) (hv : v ∈ (P.row i).levels)
    (hj : j < P.N) (hw : w ∈ (P.row j).levels) (hij : i < j) :
    P.stamp i v < P.stamp j w :=
  ((mem_levels hi).mp hv).2.trans_le ((P.dates hij hj.le).trans ((mem_levels hj).mp hw).1)

lemma identity (hi : i < P.N) (hv : v ∈ (P.row i).levels)
    (hj : j < P.N) (hw : w ∈ (P.row j).levels) (he : P.stamp i v = P.stamp j w) :
    i=j ∧ v=w := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact False.elim ((ordered hi hv hj hw hij).ne he)
  · exact ⟨rfl,add_left_cancel he⟩
  exact False.elim ((ordered hj hw hi hv hji).ne he.symm)

lemma before (hi : i < P.N) (hv : v ∈ (P.row i).levels)
    (hj : j < P.N) (hw : w ∈ (P.row j).levels) (he : P.stamp j w ≤ P.stamp i v)
    (hy : y ∈ P.scene j w) : y ∈ P.Past i v := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact False.elim (he.not_gt (ordered hi hv hj hw hij))
  · exact mem_union_left _ (mem_biUnion.mpr ⟨w,mem_filter.mpr
      ⟨hw,Nat.le_of_add_le_add_left he⟩,hy⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr hji,mem_biUnion.mpr ⟨w,hw,hy⟩⟩)

lemma lookup (P : Production e R c) (hn : n ≤ P.N) (hl : P.date 0 ≤ t) (hu : t < P.date n) :
    ∃ i < n, ∃ v ∈ (P.row i).levels, P.stamp i v=t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : t < P.date n
    · obtain ⟨i,hi,hx⟩ := ih (by omega) h
      exact ⟨i,by omega,hx⟩
    have hh : P.stamp n (t-(P.G.B n).height) = t := by unfold stamp date at *; omega
    exact ⟨n,Nat.lt_succ_self _,_,(mem_levels hn).mpr (by rw [hh]; exact ⟨not_lt.mp h,hu⟩),hh⟩

lemma cast_mem (P : Production e R c) :
    x ∈ P.cast ↔ ∃ i < P.N, ∃ v ∈ (P.row i).levels, x ∈ P.scene i v := by
  simp only [cast,block,mem_biUnion,mem_range]

end Production

end Erdos749.Sound
