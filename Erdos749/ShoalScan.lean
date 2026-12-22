import Erdos749.ShoalCatch

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
  {A : Set ℕ}
open Jetty (sum_val)

def pivot (l n : ℕ) := max (lane l).b (lane n).a

lemma pivot_good (ha : (lane n).a ≤ l) : pivot l n ∈ spots l :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨le_max_left ..,max_le (lane l).right ha⟩,
    (high_edge l).max (low_edge n)⟩

def callsAt (R : Plate l) (U V : Word n) :=
  scan (stamp R) (pivot l n) (trail l n (pivot l n)) U.val V.val

lemma far_ticket (ha : (lane n).a ≤ l) (hu : l ≤ (lane n).b)
    {α : Mark l} (hy : (y:Word l) ∈ launch R α)
    (he : (y:Word (lane n).a) = (U.val:Word (lane n).a)) (hv : agrees iₙ V y) :
    (α,(lane l).front y) ∈ callsAt R U V := by
  have hh := pivot_good ha
  have h := hu.trans (lane n).right
  obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hh).1
  apply scan_mem hl hr (ticket hy) (low_mono h) _ he h (sum_val V y)
  · exact mem_biUnion.mpr ⟨iₙ,mem_univ _,strip (le_max_right ..) (mem_filter.mp hh).2 hu hv⟩
  · rcases le_total (lane l).b (lane n).a with h'|h'
    · exact Or.inl (max_le h' le_rfl)
    exact Or.inr (max_eq_left h')



lemma scanned (hn : Mature n) (ha : (lane n).a ≤ l) (hu : l ≤ (lane n).b)
    (hr : Licensed R L) (U V : Word n) : (callsAt R U V).card ≤ 8*L := by
  have he := scheduled hn (hu.trans (lane n).right) ha
  have hh := pivot_good ha
  unfold callsAt scan Packet.batch
  apply le_trans (card_biUnion_le_card_mul _ _ L ?_)
  · rw [card_univ,Fintype.card_prod,Fintype.card_fin,port_card]
  exact fun _ _ => hr.strong _ (probe_in he hh) (probe_bound hr.ready he hh) _

lemma screened (hn : Mature n) (ha : (lane n).a ≤ l) (hu : l < (lane n).b)
    (sl : Start l) (hr : Licensed R L)
    (hy : ∀ y ∈ Y, y ∈ house A R)
    (he : ∀ y ∈ Y, (y:Word (lane n).a) = (U.val:Word (lane n).a))
    (hv : ∀ y ∈ Y, agrees iₙ V y) :
    Y.card ≤ 2048*L*purse n := by
  have hh : Y.card ≤ (callsAt R U V).card * (256*clash n l) := by
    apply ticket_bound (R:=R) hn hr.ready (hu.le.trans (lane n).right) _
      (far_lifts hn hr.ready sl ha hu hy hv) _ he hv
    intro y h
    obtain ⟨j,hj⟩ := store_mem.mp (house_mem (hy y h)).1
    exact ⟨j,hj,far_ticket ha hu.le hj (he _ h) (hv _ h)⟩
  apply hh.trans
  apply (Nat.mul_le_mul (scanned hn ha hu.le hr _ _)
    (Nat.mul_le_mul_left _ (clash_small n l))).trans
  exact le_of_eq (by ring)

end Erdos749.Shoal
