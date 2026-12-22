import Erdos749.EstuaryMatch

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

variable {σ : Table n} {a₁ a₂ : Credits n} {X X' Y Y' : Bodies n}

structure Race (σ : Table n) (a₁ a₂ : Credits n) (X Y X' Y' : Bodies n) : Prop where
  left : readout σ X-a₁ ∈ stock n false
  right : readout σ Y-a₂ ∈ stock n true
  left' : readout σ X'-a₁ ∈ stock n false
  right' : readout σ Y'-a₂ ∈ stock n true

namespace Race

lemma at_site (h : Race σ a₁ a₂ X Y X' Y') (hn : Mature n) (i : ↥(sites n))
    (hx : jump (wind σ X i) = jump (wind σ X' i))
    (hy : jump (wind σ Y i) = jump (wind σ Y' i))
    (he : localWord n X.1 X.2 i.val + localWord n Y.1 Y.2 i.val =
      localWord n X'.1 X'.2 i.val + localWord n Y'.1 Y'.2 i.val) :
    localWord n X.1 X.2 i.val = localWord n X'.1 X'.2 i.val := by
  have hh : (readout σ X-a₁) i + (readout σ Y-a₂) i =
      (readout σ X'-a₁) i + (readout σ Y'-a₂) i := by
    simp only [Pi.sub_apply,readout,hx,hy]
    linear_combination (norm := abel) he
  have hu := unique hn i.val (stock_mem.mp h.left i) (stock_mem.mp h.right i)
    (stock_mem.mp h.left' i) (stock_mem.mp h.right' i) hh
  simpa only [Pi.sub_apply,readout,hx,sub_left_inj] using hu

lemma at_low (h : Race σ a₁ a₂ X Y X' Y') (hn : Mature n) (i : ↥(sites n))
    (hl : i.val < cove n)
    (he : localWord n X.1 X.2 i.val + localWord n Y.1 Y.2 i.val =
      localWord n X'.1 X'.2 i.val + localWord n Y'.1 Y'.2 i.val) :
    localWord n X.1 X.2 i.val = localWord n X'.1 X'.2 i.val :=
  h.at_site hn i ((wind_low hn _ _ _ hl).trans (wind_low hn _ _ _ hl).symm)
    ((wind_low hn _ _ _ hl).trans (wind_low hn _ _ _ hl).symm) he

lemma first (h : Race σ a₁ a₂ X Y X' Y') (hn : Mature n) (he : X.1+Y.1=X'.1+Y'.1) :
    X.1=X'.1 := by
  apply chase_all hn (Segment.initial hn)
  intro i hi hl hu hx
  have hw := grid_stop hn (mem_sites.mp hi).2 hn.align_place hu
  have ht := sum_eq he (by omega : i-lo n+grain n i ≤ place n-lo n) hx
  have hh := h.at_low hn ⟨i,hi⟩ (hu.trans_le ((place_tip n).trans hn.tip_end))
  simp only [localWord,ite_eq_left hu] at hh
  exact hh ht

lemma low (h : Race σ a₁ a₂ X Y X' Y') (hn : Mature n) (he : X.2+Y.2=X'.2+Y'.2) :
    bot (cove n-tip n) X.2 = bot (cove n-tip n) X'.2 := by
  apply chase hn (Segment.lower hn)
  intro i hi hl hu hx
  have hw := (mem_sites.mp hi).end_le hn
  have ht := sum_eq he (by omega : i-tip n+grain n i ≤ Narrows.edge n-tip n) hx
  have hh := h.at_low hn ⟨i,hi⟩ hu
  simp only [localWord,ite_eq_right ((place_tip n).trans hl).not_gt] at hh
  exact hh ht

lemma whole (h : Race σ a₁ a₂ X Y X' Y') (hn : Mature n)
    (hf : X.1+Y.1=X'.1+Y'.1) (he : X.2+Y.2=X'.2+Y'.2) : X=X' := by
  have hx := h.first hn hf
  have hl := h.low hn he
  have hX : address n X.1 X.2 = address n X'.1 X'.2 := Prod.ext hx hl
  have hY : address n Y.1 Y.2 = address n Y'.1 Y'.2 := by
    rw [hx] at hf
    exact Prod.ext (add_left_cancel hf) (sum_bot he (Nat.sub_le_sub_right hn.cove_edge _) hl)
  refine Prod.ext hx ?_
  apply chase_all hn (Segment.after hn)
  intro i hi ha _ hu
  have hw := (mem_sites.mp hi).end_le hn
  have ht := sum_eq he (by omega : i-tip n+grain n i ≤ Narrows.edge n-tip n) hu
  have hh := h.at_site hn ⟨i,hi⟩ (by rw [wind,wind,hX]) (by rw [wind,wind,hY])
  simp only [localWord,ite_eq_right ((place_tip n).trans ha).not_gt] at hh
  exact hh ht

end Race

theorem rigid (hn : Mature n) (σ : Table n) (z : Word n) :
    Rigid (go hn σ z) (stock n false) (stock n true) := by
  intro a b x y
  obtain ⟨X,rfl⟩ := (decode hn σ).surjective x
  obtain ⟨Y,rfl⟩ := (decode hn σ).surjective y
  change readout σ X-a ∈ _ → readout σ Y-a ∈ _ →
    go hn σ z (readout σ X)-b ∈ _ → go hn σ z (readout σ Y)-b ∈ _ →
    readout σ X=readout σ Y
  rw [go_read,go_read]
  intro hx hy hu hv
  have h : Race σ a b X (mate z X) Y (mate z Y) := ⟨hx,hu,hy,hv⟩
  have hf := (mate_first z X).trans (mate_first z Y).symm
  have he := h.first hn hf
  apply congrArg (readout σ)
  apply h.whole hn hf
  rw [he] at hf
  rw [mate_second,mate_second,he,add_left_cancel hf]

end Erdos749.Estuary
