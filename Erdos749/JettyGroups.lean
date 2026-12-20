import Erdos749.JettyFinance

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

variable {b₀ B : ℝ}

def gate (n : ℕ) := (lane n).width/64

def rung (n j : ℕ) := radius n * (j+1)^4

def stop (n j : ℕ) := min (rung n (j+1)) (gate n)

def hops (n : ℕ) := (range n).filter fun j => rung n j < gate n

lemma gate_le (n : ℕ) : gate n ≤ (lane n).width := Nat.div_le_self ..

lemma radius_le (h : Ready n L B) : radius n ≤ gate n := by
  have := h.margin
  unfold gate;omega

lemma rung_min (n j : ℕ) : radius n ≤ rung n j :=
  Nat.le_mul_of_pos_right _ (by positivity)

lemma rung_max (h : j ∈ hops n) : rung n j ≤ (lane n).width :=
  (mem_filter.mp h).2.le.trans (gate_le _)

lemma rung_next (n j : ℕ) : rung n (j+1) = ((epoch n + 1)*(j+2))^4 := by
  rw [rung,radius,mul_pow]

lemma step_exists (h0 : radius n < d) (hd : d ≤ gate n) :
    ∃ j ∈ hops n, rung n j < d ∧ d ≤ stop n j := by
  have he : ∃ t, d ≤ rung n t := by
    refine ⟨d, le_trans (Nat.le_succ d) ?_⟩
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by unfold radius;positivity))
  have hs := Nat.find_spec he
  cases ht : Nat.find he with
  | zero =>
    rw [ht] at hs
    simp [rung] at hs
    omega
  | succ j =>
    have hm := Nat.find_min he (show j < Nat.find he by omega)
    rw [ht] at hs
    have hh := lt_of_not_ge hm
    have hj : j+1 ≤ rung n j :=
      (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
        (Nat.le_mul_of_pos_left _ (by unfold radius;positivity))
    have hn := (gate_le n).trans (Ready.width_le n)
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),hh.trans_le hd⟩,hh,le_min hs hd⟩

lemma inner_roll (h : Mature n) : Unroll n 0 (radius n) 1 :=
  fun _ hl => (clash_near h (index_mem.mp hl).1.2 (index_mem.mp hl).2.2).le

lemma mid_roll (h : Mature n) (j : ℕ) :
    Unroll n (rung n j) (stop n j) ((epoch n+1)*(j+2)) := by
  intro l hl
  obtain ⟨hl,_,he⟩ := index_mem.mp hl
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [← rung_next]
  exact (clash_rate h hl.2).trans (he.trans (min_le_left ..))

lemma outer_roll (h : Mature n) : Unroll n (gate n) (lane n).width (purse n) :=
  fun l _ => clash_small h l

def near (F : Fleet K) (P : Shell n k) (z : Word n) :=
  ((Ico ((lane n).b+1) n).biUnion fun l => shell (state F l)).filter
    (fun y : ℕ => z-y ∈ P.store (fabric n))

lemma near_size (F : Fleet K) (P : Shell n k) (z : Word n) :
    (near F P z).card ≤ (traffic F P 0 (radius n) z).card +
      (∑ j ∈ hops n, (traffic F P (rung n j) (stop n j) z).card) +
      (traffic F P (gate n) (lane n).width z).card := by
  let T (j : ℕ) := traffic F P (rung n j) (stop n j) z
  apply le_trans _ (Nat.add_le_add_right
    (Nat.add_le_add_left (card_biUnion_le (s:=hops n) (t:=T)) _) _)
  apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨hy,hz⟩ := mem_filter.mp hy
  obtain ⟨l,hl,hr⟩ := mem_biUnion.mp hy
  obtain ⟨hb,hl⟩ := mem_Ico.mp hl
  have hit {a b : ℕ} (ht : a < n-l) (hu : n-l ≤ b) : y ∈ traffic F P a b z :=
    mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨l,index_mem.mpr ⟨⟨hb,hl⟩,ht,hu⟩,hr⟩,hz⟩
  rcases le_or_gt (n-l) (radius n) with hi|hi
  · exact mem_union_left _ (mem_union_left _ (hit (by omega) hi))
  rcases le_or_gt (n-l) (gate n) with hg|hg
  · obtain ⟨j,hj,h1,h2⟩ := step_exists hi hg
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hit h1 h2⟩))
  · exact mem_union_right _ (hit hg (by unfold Lane.width;omega))

end Erdos749.Jetty
