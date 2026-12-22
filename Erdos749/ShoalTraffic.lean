import Erdos749.ShoalPin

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

def offsetTarget (n : ℕ) (θ : Focus n l) (e : Ports) := θ.1 - (lane n).offset e

def winners (A : Set ℕ) (R : Plate l) (i : Mark n) (θ : Focus n l)
    (E : Finset (Word (lane n).width)) :=
  univ.biUnion fun e : Ports => meet (distinct A R i θ.2) E (offsetTarget n θ e)

lemma win_size (A : Set ℕ) (R : Plate l) (i : Mark n) (θ : Focus n l)
    (E : Finset (Word (lane n).width)) :
    (winners A R i θ E).card ≤ ∑ e, mixed (distinct A R i θ.2) E (offsetTarget n θ e) :=
  card_biUnion_le

lemma win_mem (hn : Mature n) (ht : Near l n) (hy : y ∈ single A R P z iₙ) :
    (lane n).front y ∈ winners A R iₙ (aim l z) (P iₙ) := by
  have hr : z-y ∈ launch P iₙ := (mem_filter.mp hy).2
  have hm := distinct_mem hn ht (mem_filter.mp hy).1 (agrees_of (P := P) hr)
  obtain ⟨q,hq⟩ := (lane n).front_sum (sum_val z y)
  refine mem_biUnion.mpr ⟨q,mem_univ _,mem_meet.mpr ⟨hm,?_⟩⟩
  have hh : (lane n).front z.val - (lane n).offset q - (lane n).front y =
      (lane n).front (z-y).val := by rw [← hq,add_sub_cancel_right]
  simp only [offsetTarget,aim,hh]
  exact ((lane n).mem_deck.mp hr).1

def volume (A : Set ℕ) (R : Plate l) (P : Plate n) (θ : Focus n l) :=
  ∑ α, (winners A R α θ (P α)).card

lemma traffic_bound (hn : Mature n) (ht : Near l n) (sl : Start l) (sn : Start n) (hr : Licensed R L) (P : Plate n) (z : Word n) :
    (traffic A R P z).card ≤ volume A R P (aim l z) * (2048*L*clash n l) := by
  unfold volume
  rw [sum_mul]
  apply (traffic_size ..).trans
  apply sum_le_sum
  intro i _
  apply count_rows _ _ _ (fun y hy => win_mem hn ht hy)
  intro w _
  exact narrow_count (V:=z) (iₙ:=i) hn ht sl sn hr
    (fun _ hy => (mem_filter.mp (mem_cell.mp hy).1).1)
    (fun _ hy => (mem_cell.mp hy).2)
    (fun _ hy => agrees_of (P:=P) (mem_filter.mp (mem_cell.mp hy).1).2)

lemma volume_light {Ω : Type} [Fintype Ω] {M : ℝ} (hb : 0 < b₀)
    {f : Ω → Finset (Word (lane n).width)}
    (h : ∀ E ∈ options A R n, ∀ t,
      Light (fun i => (mixed E (f i) t : ℝ)) b₀ M)
    (θ : Focus n l) :
    Light (fun w : Mark n → Ω =>
      (volume A R (f ∘ w) θ : ℝ)) (4*b₀) (2*copies n*(4*M)) := by
  have ht : (Fintype.card Ports : ℝ) = 4 := by rw [port_card];norm_num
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

end Erdos749.Shoal
