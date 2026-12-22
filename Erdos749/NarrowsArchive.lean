import Erdos749.NarrowsBalance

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

variable {P : Plate n} {R : Plate l} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ}
  {W : Finset (Word (lane n).width)}

open Packets

def archive (A : Set ℕ) (F : Fleet) (n : ℕ) :=
  (range n).biUnion fun l => house A (F l)

lemma in_archive {x : ℕ} : x ∈ archive A F n ↔ ∃ l<n, x ∈ house A (F l) := by
  simp [archive]

def queue (A : Set ℕ) (F : Fleet) (n : ℕ) (z : Word n) :=
  (archive A F n).filter fun y : ℕ => z-y ∈ store (F n)

lemma old_ways (A : Set ℕ) (F : Fleet) (n t : ℕ) :
    Packets.ways (house A (F n)) (archive A F n) t ≤ (queue A F n t).card := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨x,y⟩ h
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp h
    change x+y=t at he
    change x ∈ house _ _ at hx
    apply mem_filter.mpr
    refine ⟨hy,?_⟩
    change (t:Word n) - y ∈ store (F n)
    rw [← he,Nat.cast_add,add_sub_cancel_right]
    exact (house_mem hx).1
  rintro ⟨x,y⟩ h ⟨u,v⟩ g he
  have hh := (mem_solutions.mp h).2
  have hg := (mem_solutions.mp g).2
  simp only [Prod.mk.injEq] at *
  omega

lemma line_count (h : Ready n K L B) (hf : Coherent A K C L b₀ B F)
    (sn : Start n) (hB : 0 < B) (z : Word n) :
    (queue A F n z).card ≤ 36*L*4 + ∑ l ∈ recent n, (traffic A (F l) (F n) z).card := by
  let T := (queue A F n z).filter fun y => y < 4*4^(lane n).a
  have ht : T.card ≤ 36*L*4 := early_count (z:=z) (scale h hB) (hf.at_start h sn).licence
    (fun _ hy => (mem_filter.mp hy).2) (fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).2)
  have he : queue A F n z ⊆ T ∪ (recent n).biUnion (fun l => traffic A (F l) (F n) z) := by
    intro y hy
    obtain ⟨h0,h1⟩ := mem_filter.mp hy
    obtain ⟨l,hl,h2⟩ := in_archive.mp h0
    have sl := (hf.active h2).2.1
    rcases lt_or_ge l (lane n).a with ha|ha
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,below sl ha
        ((lane n).left.trans (lane n).right) (run_low h.old) h2⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_Ico.mpr ⟨ha,hl⟩,sl⟩,
      mem_filter.mpr ⟨h2,h1⟩⟩)
  exact (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add ht card_biUnion_le))

def feeTotal (K C L : ℕ) (b₀ : ℝ) :=
  4096*C*K + 36*L*4 + (base L b₀ + 2*levy L b₀)

lemma fee_pos (hL : 0 < L) (hb : 0 < b₀) (K C : ℕ) : 0 < feeTotal K C L b₀ := by
  unfold feeTotal base levy
  positivity

theorem house_cost (h : Ready n K L B) (hf : Coherent A K C L b₀ B F)
    (sn : Start n) (ha : Roof K A) (hb : 0 < b₀) (hB : 0 < B) (t : ℕ) :
    (Packets.ways (house A (F n)) (archive A F (n+1)) t : ℝ) ≤
      feeTotal K C L b₀ * tempo (desk n).width := by
  have he : archive A F (n+1) = house A (F n) ∪ archive A F n := by
    rw [archive,range_add_one,biUnion_insert];rfl
  rw [he]
  have hw := (ways_union (house A (F n)) (house A (F n)) (archive A F n) t).trans
    (Nat.add_le_add (house_same ha (hf.at_start h sn).cover t)
      ((old_ways A F n t).trans (line_count h hf sn hB t)))
  apply (Nat.cast_le.mpr hw).trans
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sum]
  apply (add_le_add (self_price h C) (add_le_add le_rfl (group_price h hf sn hb hB t))).trans
  push_cast
  unfold feeTotal
  linarith only [mul_le_mul_of_nonneg_left h.unit (by positivity : 0 ≤ (36:ℝ)*L*4)]

end Erdos749.Narrows
