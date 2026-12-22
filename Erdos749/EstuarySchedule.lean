import Erdos749.EstuaryRace

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

abbrev Circuit (n : ℕ) := Draw (Credits n) (track (quota n))
abbrev Wire (n : ℕ) := Fin (track (quota n))

def graph (hn : Mature n) (σ : Table n) (z : Word n) :=
  bank (go hn σ z) (stock n false) (stock n true)

/-- Choose all rows and columns BEFORE choosing any guard. Only the
bound on the number of deficient guards is needed for simultaneous
selection with the old-layout avoidance tests. -/
theorem plan (hn : Mature n) :
    ∃ D : Circuit n, 4*(deficient (graph hn) (quota n) D).card ≤ Fintype.card (Table n) :=
  draw (graph hn) (stock_balance hn) (fun σ z => (rigid hn σ z).balanced)

def circuit (n : ℕ) : Circuit n :=
  if hn : Mature n then (plan hn).choose else (fun _ => 0,fun _ => 0)

def failures (hn : Mature n) := deficient (graph hn) (quota n) (circuit n)

lemma failures_small (hn : Mature n) : 4*(failures hn).card ≤ Fintype.card (Table n) := by
  rw [failures,circuit,dite_eq_left hn]
  exact (plan hn).choose_spec

def blanks (hn : Mature n) (σ : Table n) (k : ℕ) :=
  univ.filter (fun z : Word n => Away k (quota n) (graph hn σ z) (circuit n))

lemma blanks_count (hn : Mature n) {σ : Table n} (hg : σ ∉ failures hn)
    (hk : 1 ≤ k) (hu : 16*k ≤ quota n) :
    ((blanks hn σ k).card:ℝ) ≤ shade k * 4^n := by
  have hh := paid (graph hn) hg hk hu
  rw [word_card,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact hh

def phase (n : ℕ) (c : Bool) : Wire n → Credits n :=
  if c then (circuit n).2 else (circuit n).1

def film (n : ℕ) (c : Bool) (t : Wire n) (i : ℕ) :=
  if hi : i ∈ sites n then Harbor.slide (arm n c i) (phase n c t ⟨i,hi⟩) else ∅

theorem reached (hn : Mature n) {σ : Table n} {z : Word n} (hz : z ∉ blanks hn σ k) :
    ∃ (i j : Wire n) (X : Bodies n), i.val < portions k (quota n) ∧
      j.val < portions k (quota n) ∧
      readout σ X-phase n false i ∈ stock n false ∧
      readout σ (mate z X)-phase n true j ∈ stock n true := by
  have hh : ¬ Away k (quota n) (graph hn σ z) (circuit n) :=
    fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)
  unfold Away graph at hh
  push Not at hh
  obtain ⟨i,j,hi,hj,he⟩ := hh
  obtain ⟨x,hx,hy⟩ := bank_mem.mp he
  obtain ⟨X,rfl⟩ := (decode hn σ).surjective x
  refine ⟨i,j,X,hi,hj,hx,?_⟩
  rw [← go_read hn σ z X]
  exact hy

end Erdos749.Estuary
