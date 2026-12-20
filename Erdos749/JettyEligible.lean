import Erdos749.JettyFare

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

def Near (l n : ℕ) := (lane n).b < l ∧ l < n

lemma Near.spot (h : Near l n) : (lane n).b ∈ spots l :=
  station (high_mono h.2.le) h.1.le (high_edge n)

def trial (l n t : ℕ) (e : Fin 2) :=
  Splice.cut (lane l).b (lane n).b t - (e.val:Word ((lane n).b-(lane l).b))

def viable (l n t y : ℕ) :=
  ∃ e : Fin 2, trial l n t e - Splice.cut (lane l).b (lane n).b y ∈ trim l (lane n).b

def shadow (R : Shell l j) (n t : ℕ) :=
  (shell (R.store (fabric l))).filter (viable l n t)

def partners (R : Shell l j) (n t : ℕ) := (shadow R n t).image (lane n).front

lemma viable_step (h : Near l n) (hn : Mature n) (hv : agrees u V y)
    (ht : Splice.cut (lane l).b (lane n).b V.val = Splice.cut (lane l).b (lane n).b t) :
    viable l n t y := by
  obtain ⟨e,he,hh⟩ := cut_sum (lane n).right (sum_val V y) (lane l).b
  have hw := white_trim (hn.crossing h.1) (high_edge l) le_rfl hv
  refine ⟨⟨e,he⟩,?_⟩
  rw [trial,← ht,← hh]
  dsimp only
  rw [add_sub_cancel_right,add_sub_cancel_right]
  exact hw

def group (R : Shell l j) (n t : ℕ) :=
  univ.biUnion fun e => region R (lane n).b (trim l (lane n).b) (trial l n t e)

lemma group_size (h : Near l n) (hr : Licensed R L) (t : ℕ) :
    (group R n t).card ≤ 8*L*j*2^((lane l).a+(l-(lane n).b)) := by
  have hi := high_mono h.2.le
  let r := 4*L*j*2^((lane l).a+(l-(lane n).b))
  apply (card_biUnion_le ..).trans
  apply le_trans (b := ∑ _e : Fin 2, r)
  · apply sum_le_sum
    intro e _
    exact Splice.mass hi h.1.le hr.regular hr.many (broad_in h.spot) (trial l n t e)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by unfold r;ring)

lemma group_mem (h : Near l n) {i : Tags j} (hy : (y:Word l) ∈ R.layer (fabric l) i)
    (hv : viable l n t y) : (i,(lane l).front y) ∈ group R n t := by
  obtain ⟨e,he⟩ := hv
  refine mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨R.ticket _ hy,?_⟩⟩
  dsimp only
  rw [(lane l).mid_val h.1.le]
  exact he

end Erdos749.Jetty
