import Erdos749.BasinCalm

/-! No sacrificial waiting interval. At every boundary the previous
stage already obeys the smaller of the two prices. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}


def nextCut (s : ℕ) := s + Inlet.span (epoch s)

lemma moves (h : Window (epoch s) s) : s < nextCut s := by
  obtain ⟨_,_⟩ := h.comfort
  unfold nextCut Inlet.span
  omega

lemma earlier (s : ℕ) : nextCut s ≤ nextAt s := Nat.le_add_right ..

lemma advances_one (h : Window (epoch s) s) : epoch (nextCut s) ≤ epoch s+1 :=
  (epoch_mono (earlier _)).trans (increment h)

lemma past_join (h : Window (epoch s) s) : clearAt s (epoch s) ≤ first (nextCut s) := by
  obtain ⟨_,_⟩ := h.comfort
  unfold clearAt first nextCut Inlet.span
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma raised (h : e ≤ n) : scale e ≤ scale n := by
  unfold scale
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma proceed (h : Window (epoch s) s) (hZ : Stage X Y s (epoch s) c) :
    Base Y (nextCut s) (epoch (nextCut s)) := by
  have he := epoch_mono (moves h).le
  exact ⟨hZ.ends,fun t => (hZ.global t).trans (raised he),
    fun t ht => (hZ.tail t ((past_join h).trans ht)).trans (budget_mono he)⟩

structure Route (S : ℕ → ℕ) (Z : ℕ → Finset ℕ) (c : ℕ) : Prop where
  live : ∀ i, Window (epoch (S i)) (S i)
  next : ∀ i, S (i+1) = nextCut (S i)
  zero : Z 0 = ∅
  stages : ∀ i, Stage (Z i) (Z (i+1)) (S i) (epoch (S i)) c

structure Station (d : ℕ) where
  date : ℕ
  old : Finset ℕ
  high : threshold d ≤ date
  base : Base old date (epoch date)

lemma push (hd : 2048 ≤ d) (hs : ∀ e ≥ d, step c e) (V : Station d) :
    ∃ V' : Station d, V'.date = nextCut V.date ∧
      Stage V.old V'.old V.date (epoch V.date) c := by
  have hw := epoch_window hd V.high
  obtain ⟨Z,hZ⟩ := hs _ (threshold_le V.high) _ hw _ V.base
  exact ⟨⟨_,Z,V.high.trans (moves hw).le,proceed hw hZ⟩,rfl,hZ⟩

theorem ongoing : ∃ S Z c, Route S Z c := by
  obtain ⟨c,hc⟩ := renewable
  obtain ⟨d,hd⟩ := eventually_atTop.mp (hc.and (eventually_ge_atTop 2048))
  have ho : 2048 ≤ d := (hd d le_rfl).2
  have h : ∀ e ≥ d, step c e := fun _ h => (hd _ h).1
  choose f hf using push ho h
  let V : Station d := ⟨threshold d,∅,le_rfl,base_zero ..⟩
  let U : ℕ → Station d := Nat.rec V (fun _ T => f T)
  exact ⟨fun i => (U i).date,fun i => (U i).old,c,
    fun i => epoch_window ho (U i).high,fun i => (hf (U i)).1,
    rfl,fun i => (hf (U i)).2⟩

end Erdos749.Basin
