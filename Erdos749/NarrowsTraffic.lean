import Erdos749.NarrowsFocus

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
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
  {A : Set ℕ}
open Jetty (sum_val)
variable {z : Word n} {b₀ : ℝ}

def traffic (A : Set ℕ) (R : Plate l) (P : Plate n) (z : Word n) :=
  (house A R).filter (fun y : ℕ => z-y ∈ store P)

def single (A : Set ℕ) (R : Plate l) (P : Plate n) (z : Word n) (i : Mark n) :=
  (house A R).filter fun y : ℕ => z-y ∈ launch P i

lemma traffic_size (A : Set ℕ) (R : Plate l) (P : Plate n) (z : Word n) :
    (traffic A R P z).card ≤ ∑ i, (single A R P z i).card := by
  apply by_cover
  intro y hy
  obtain ⟨i,hi⟩ := store_mem.mp (mem_filter.mp hy).2
  exact ⟨i,mem_univ _,mem_filter.mpr ⟨(mem_filter.mp hy).1,hi⟩⟩

def offsetTarget (n : ℕ) (θ : Focus n l) (e : Receipt) := settle n θ.1 e

def wins (A : Set ℕ) (R : Plate l) (i : Mark n) (θ : Focus n l)
    (E : Finset (Word (desk n).width)) :=
  univ.biUnion fun e : Receipt => meet (distinct A R i θ.2) E (offsetTarget n θ e)

lemma win_size (A : Set ℕ) (R : Plate l) (i : Mark n) (θ : Focus n l)
    (E : Finset (Word (desk n).width)) :
    (wins A R i θ E).card ≤ ∑ e, mixed (distinct A R i θ.2) E (offsetTarget n θ e) :=
  card_biUnion_le

lemma win_mem (hn : Mature n) (hl : Mature l) (ht : Near l n) (hy : y ∈ single A R P z iₙ) :
    face n y ∈ wins A R iₙ (zoom l z) (P iₙ) := by
  have hr : z-y ∈ launch P iₙ := (mem_filter.mp hy).2
  have hm := distinct_mem hn hl ht (mem_filter.mp hy).1 (launch_mem.mp hr).2
  obtain ⟨q,hq⟩ := face_sum hn (sum_val z y)
  refine mem_biUnion.mpr ⟨q,mem_univ _,mem_meet.mpr ⟨hm,?_⟩⟩
  have hh : settle n (face n z.val) q - face n y =
      face n (z-y).val := by rw [← hq,add_sub_cancel_right]
  simp only [offsetTarget,zoom,hh]
  exact (launch_mem.mp hr).1

def volume (A : Set ℕ) (R : Plate l) (P : Plate n) (θ : Focus n l) :=
  ∑ α, (wins A R α θ (P α)).card

lemma traffic_bound (hn : Mature n) (ht : Near l n) (sl : Start l) (sn : Start n) (hr : Licensed R L) (P : Plate n) (z : Word n) :
    (traffic A R P z).card ≤ volume A R P (zoom l z) * (128*L*clash n l) := by
  unfold volume
  rw [sum_mul]
  apply (traffic_size ..).trans
  apply sum_le_sum
  intro i _
  apply count_rows _ _ _ (fun y hy => win_mem hn hr.ready ht hy)
  intro w _
  exact narrow_count (V:=z) (iₙ:=i) hn ht sl sn hr
    (fun _ hy => (mem_filter.mp (mem_cell.mp hy).1).1)
    (fun _ hy => (mem_cell.mp hy).2)
    (fun _ hy => (launch_mem.mp (mem_filter.mp (mem_cell.mp hy).1).2).2)

lemma volume_light {Ω : Type} [Fintype Ω] {M : ℝ} (hb : 0 < b₀)
    {f : Ω → Finset (Word (desk n).width)}
    (h : ∀ E ∈ options A R n, ∀ t,
      Light (fun i => (mixed E (f i) t : ℝ)) b₀ M)
    (θ : Focus n l) :
    Light (fun w : Mark n → Ω =>
      (volume A R (f ∘ w) θ : ℝ)) (16*b₀) (2*copies n*(16*M)) := by
  have ht : (Fintype.card Receipt : ℝ) = 16 := by exact_mod_cast (card_univ.symm.trans receipts : Fintype.card Receipt = 16)
  rw [← ht]
  apply Keel.layer_law hb (fun i e w =>
    (mixed (distinct A R i θ.2) (f w) (offsetTarget n θ e) : ℝ))
  · exact fun _ _ => h _ (offered ..) _
  · intro w
    refine ⟨by positivity,?_⟩
    unfold volume
    push_cast
    apply sum_le_sum
    intro i _
    exact_mod_cast win_size A R i θ (f (w i))
  · exact fun _ _ _ => by positivity

end Erdos749.Narrows
