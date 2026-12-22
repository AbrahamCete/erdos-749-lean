import Erdos749.NarrowsBranch

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {σ τ : Table n} {uₙ : Mark n}

def screen (σ : Table n) (u : Mark n) (i : ℕ) (hi : i ∈ sites n) (x : ℕ) :=
  shift (ribbon n u i) (adjust σ i hi x)

def Seen (σ : Table n) (u : Mark n) (x : ℕ) :=
  ∀ i (hi : i ∈ sites n), digit i (grain n i) x ∈ screen σ u i hi x

lemma screen_eq (h : Mature n) (σ τ : Table n) (u : Mark n) (hi : i ∈ sites n)
    (ht : Guard n i → σ = τ) (he : (x:Word i) = (y:Word i)) :
    screen σ u i hi x = screen τ u i hi y := by
  unfold screen adjust
  split
  · rename_i hg
    rw [ht hg,key_eq h (hg.high h) he]
  rfl

lemma screen_fixed (h : Mature n) (σ : Table n) (u : Mark n) (hi : i ∈ sites n)
    (he : (x:Word i) = (y:Word i)) :
    screen σ u i hi x = screen σ u i hi y := screen_eq h _ _ _ _ (fun _ => rfl) he

lemma clear_screen (h : ¬Guard n i) (σ : Table n) (u : Mark n) (hi : i ∈ sites n) (x : ℕ) :
    screen σ u i hi x = ribbon n u i := by
  rw [screen,adjust,ite_eq_right h,shift_zero]

lemma Seen.crop (h : Seen σ uₙ x) (hi : i ∈ sites n) (hg : ¬Guard n i) :
    digit i (grain n i) x ∈ ribbon n uₙ i := by
  simpa only [clear_screen hg] using h i hi

lemma Seen.cast (hs : Seen σ uₙ x) (h : Mature n) (he : (x:Word n) = (y:Word n)) :
    Seen σ uₙ y := by
  intro i hi
  have hh := (mem_sites.mp hi).right h
  rw [← screen_fixed h _ _ _ (cast_down ((Nat.le_add_right ..).trans hh) he)]
  have hh' : digit i (grain n i) x = digit i (grain n i) y := cast_top hh he
  rw [← hh']
  exact hs i hi

end Erdos749.Narrows
