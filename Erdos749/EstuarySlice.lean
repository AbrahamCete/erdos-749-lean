import Erdos749.NarrowsGain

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

variable {P : Plate n} {c : Bool} {iₙ : Wire n} {X : Bodies n}
  {F : Fleet} {A : Set ℕ} {b₀ : ℝ}

def selected (k n : ℕ) := (univ : Finset (Wire n)).filter fun i => i.val < portions k (quota n)

lemma selected_mem : iₙ ∈ selected k n ↔ iₙ.val < portions k (quota n) :=
  by simp [selected]

lemma selected_size (k n : ℕ) : (selected k n).card ≤ 8*k*quota n := by
  rw [← card_range (8*k*quota n)]
  exact card_le_card_of_injOn Fin.val
    (fun _ h => mem_range.mpr (selected_mem.mp h)) Fin.val_injective.injOn

def slice (k : ℕ) (P : Plate n) :=
  univ.biUnion fun c => (selected k n).biUnion fun i => launch P (spare n c i)

lemma slice_mem {z : Word n} :
    z ∈ slice k P ↔ ∃ c, ∃ i ∈ selected k n, z ∈ launch P (spare n c i) := by
  simp [slice,or_comm]

lemma slice_mono (h : j ≤ k) (P : Plate n) : slice j P ⊆ slice k P := by
  intro z hz
  obtain ⟨c,i,hi,hu⟩ := slice_mem.mp hz
  exact slice_mem.mpr ⟨c,i,selected_mem.mpr ((selected_mem.mp hi).trans_le
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h))),hu⟩

lemma slice_store (k : ℕ) (P : Plate n) : slice k P ⊆ store P := by
  intro z hz
  obtain ⟨c,i,_,hu⟩ := slice_mem.mp hz
  exact store_mem.mpr ⟨_,hu⟩

lemma valid (hn : Mature n)
    (hx : Splice.cut (lo n) (place n) z = X.1)
    (hy : Splice.cut (tip n) (Narrows.edge n) z = X.2) :
    Seen (Narrows.chart n) (spare n c iₙ) z ↔
      readout (Narrows.chart n) X - phase n c iₙ ∈ stock n c := by
  rw [stock_mem]
  have h (i : ℕ) (hi : i ∈ sites n) :
      digit i (grain n i) z ∈ screen (Narrows.chart n) (spare n c iₙ) i hi z ↔
      (readout (Narrows.chart n) X - phase n c iₙ) ⟨i,hi⟩ ∈ arm n c i := by
    rw [screen,shift_mem,spare_eq,film,dite_eq_left hi,Harbor.mem_slide,
      Pi.sub_apply,readout,local_eq hn (mem_sites.mp hi) hx hy,adjust,address_eq hn hx hy]
    rfl
  exact ⟨fun hs i => (h i.val i.property).mp (hs i.val i.property),
    fun hs i hi => (h i hi).mpr (hs ⟨i,hi⟩)⟩

lemma listed (hn : Mature n)
    (hr : readout (Narrows.chart n) X - phase n c iₙ ∈ stock n c) :
    Listed (spare n c iₙ) X.1 X.2 :=
  fun _ hx hy => (valid hn hx hy).mpr hr

/-- Almost all cyclic targets are covered using only the two prefixes
of the reserved circuit, regardless of the previous clusters. -/
theorem slice_hit (hn : Mature n) (h : Result A F C L b₀ P) {z : Word n}
    (hz : z ∉ blanks hn (Narrows.chart n) k) :
    ∃ x ∈ slice k P, ∃ y ∈ slice k P, x+y=z := by
  obtain ⟨i,j,X,hi,hj,hu,hv⟩ := reached hn hz
  obtain ⟨S,rfl,hc⟩ := h.raw
  obtain ⟨x,hx,y,hy,he⟩ := fulfil hn S hc (listed hn hu) (listed hn hv)
    (mate_first z X) (mate_second z X)
  exact ⟨x,slice_mem.mpr ⟨_,i,selected_mem.mpr hi,hx⟩,
    y,slice_mem.mpr ⟨_,j,selected_mem.mpr hj,hy⟩,he⟩

end Erdos749.Estuary
