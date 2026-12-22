import Erdos749.NarrowsRecall

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ uₙ : Mark n} {jₗ vₗ : Mark l} {Y Z : Finset ℕ}
  {A : Set ℕ}
open Jetty (sum_val)

lemma high_limit (hn : Mature n) (sl : Start l) (hu : l < edge n)
    (hy : ∀ y ∈ Y, y ∈ house A R) (hv : ∀ y ∈ Y, Seen (chart n) iₙ (V-y).val)
    (hc : Short l n ∨ Fixed (cove n) Y) (hg : Same Y (face n))
    (hr : Licensed R L) (hp : ∀ y ∈ Y, (y:Word l) ∈ launch R vₗ) :
    Y.card ≤ (8*L+1)*(purse n*64) := by
  rcases lt_or_ge l (cove n) with ha|ha
  · have hs : Fixed (cove n) Y := hc.resolve_left (fun hs =>
      ha.not_ge ((hs.crossing hr.ready hn).trans (edge_le l)))
    have hh := step sl ((run_dvd (ha.le.trans hn.cove_le)).trans
      ((dvd_mul_left _ 2).trans ((run_half hn).trans hn.cove_dvd))) ha
    apply (limit_small (K:=4) hs ?_).trans
    · have he := Nat.le_mul_of_pos_left (purse n*64) (Nat.succ_pos (8*L))
      apply le_trans _ he
      have := purse_pos n
      omega
    intro y h
    have hh' := (extent (hy y h)).2
    rw [pow_succ,mul_comm] at hh'
    exact hh'.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hh))
  have hl := hu.le.trans (edge_le n)
  have he : Fixed (lo l) Y :=
    fun _ hx _ hy' => cast_down (lo_mono hl) (face_lo hn (hg _ hx _ hy'))
  have hm := recall_full hn hr ha hu.le hp hv he
    (hc.imp_left (fun hs => hs.crossing hr.ready hn))
  apply le_trans _ (Nat.mul_le_mul_right _ (hm.trans (Nat.le_succ _)))
  apply count_rows Y (face l) _ (fun _ hx => mem_image_of_mem _ hx)
  intro w _
  let Z := cell Y (face l) w
  have ht : Z ⊆ Y := fun _ h => (mem_cell.mp h).1
  have hf : Same Z (face l) := fun _ ha _ hb => (mem_cell.mp ha).2.trans (mem_cell.mp hb).2.symm
  have hb := (far_lifts hn sl ha hu hy hv).mono ht
  apply le_trans _ (Nat.mul_le_mul_right _ (clash_small n l))
  rcases hc with hc|hc
  · exact near_compare hr.ready hn hc (V:=V) (fun _ h => hv _ (ht h))
      (fun _ h => middle hr.ready (hp _ (ht h))) (hg.mono ht) hf hb
  exact late_compare hr.ready hn hl (V:=V) (fun _ h => hv _ (ht h))
    (fun _ h => middle hr.ready (hp _ (ht h))) (hg.mono ht) hf hb (hc.mono ht)

lemma far_branch (hn : Mature n) (sl : Start l) (hu : l < edge n)
    (hy : ∀ y ∈ Y, y ∈ house A R) (hv : ∀ y ∈ Y, Seen (chart n) iₙ (V-y).val)
    (hg : Same Y (face n)) (hx : Same Y (fun y => face n (V-y).val))
    (hr : Licensed R L) (hp : ∀ y ∈ Y, (y:Word l) ∈ launch R vₗ) :
    Y.card ≤ purse n*((8*L+1)*(purse n*64)) := by
  by_cases hs : Short l n
  · exact (high_limit hn sl hu hy hv (Or.inl hs) hg hr hp).trans
      (Nat.le_mul_of_pos_left _ (purse_pos n))
  have hd : Long l n := le_of_not_gt (fun h => hs ⟨hu.le.trans (edge_le n),h.le⟩)
  let f (y : ℕ) := key n (V-y).val
  have hh := (chart_fair hn).keys hn hr.ready hd hv (fun y h => middle hr.ready (hp y h))
    (fun y h => (extent (hy y h)).2)
  apply le_trans _ (Nat.mul_le_mul_right _ hh)
  apply count_rows Y f _ (fun _ hx => mem_image_of_mem _ hx)
  intro k _
  have ht : cell Y f k ⊆ Y := fun _ h => (mem_cell.mp h).1
  apply high_limit hn sl hu (fun _ h => hy _ (ht h)) (fun _ h => hv _ (ht h))
    (Or.inr _) (hg.mono ht) hr (fun _ h => hp _ (ht h))
  intro x ha y hc
  exact flip_low (V:=V) hn.cove_le (low_fixed hn (hx x (ht ha) y (ht hc))
    ((mem_cell.mp ha).2.trans (mem_cell.mp hc).2.symm))

def stale (L n : ℕ) := 2*purse n * (purse n*((8*L+1)*(purse n*64)))

lemma separate (hn : Mature n) (sl : Start l) (hu : l < edge n)
    (hy : ∀ y ∈ Y, y ∈ house A R) (hv : ∀ y ∈ Y, Seen (chart n) iₙ (V-y).val)
    (hg : Same Y (face n)) (hx : Same Y (fun y => face n (V-y).val))
    (hr : Licensed R L) : Y.card ≤ stale L n := by
  let G (j : Mark l) := Y.filter fun y : ℕ => (y:Word l) ∈ launch R j
  have hh : (univ : Finset (Mark l)).card ≤ 2*purse n := by
    rw [card_univ,marks]
    exact Nat.mul_le_mul_left _ ((copies_le hr.ready).trans (purse_mono (hu.le.trans (edge_le n))))
  apply le_trans _ (Nat.mul_le_mul_right _ hh)
  apply by_bound Y _ _ G
  · intro y h
    obtain ⟨j,hj⟩ := store_mem.mp (house_mem (hy y h)).1
    exact ⟨j,mem_univ _,mem_filter.mpr ⟨h,hj⟩⟩
  intro j _
  have ht : G j ⊆ Y := filter_subset _ _
  exact far_branch hn sl hu (fun _ h => hy _ (ht h)) (fun _ h => hv _ (ht h))
    (hg.mono ht) (hx.mono ht) hr (vₗ:=j) (fun _ h => (mem_filter.mp h).2)

end Erdos749.Narrows
