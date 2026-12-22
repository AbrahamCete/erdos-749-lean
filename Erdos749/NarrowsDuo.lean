import Erdos749.NarrowsAttend

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

def Listed (u : Mark n) (X : First n) (Y : Second n) :=
  ∀ z, Splice.cut (lo n) (place n) z = X → Splice.cut (tip n) (edge n) z = Y →
    Seen (chart n) u z

def blank (n : ℕ) : Tuning n := fun _ => 0
lemma low_attend (hn : Mature n) {X : Word (cove n-tip n)}
    (h : Attend (blank n) (tip n) (cove n) X) (k : Key n) :
    Attend (tune n k) (tip n) (cove n) X := by
  intro i hi hl hu
  rw [tune,dite_eq_left hi,ite_eq_right (no_guard hn hu)]
  exact h _ hi hl hu

lemma issue (hn : Mature n) {X : First n} {Y : Second n}
    (hx : Attend (blank n) (lo n) (place n) X)
    (hy : Attend (tune n (address n X Y)) (tip n) (edge n) Y) :
    ∃ u : Mark n, Listed u X Y := by
  have hh (i : ℕ) (hi : i ∈ sites n) :
      cleanDigit n i (tune n (address n X Y) i) (localWord n X Y i) := by
    have hs := mem_sites.mp hi
    rw [localWord]
    split
    · rename_i ht
      rw [tune,dite_eq_left hi,ite_eq_right (no_guard hn
        (ht.trans_le ((place_tip n).trans hn.tip_end)))]
      exact hx _ hi hs.1.1 ht
    rename_i ht
    exact hy _ hi (hs.1.2.2.resolve_left ht) hs.1.2.1
  unfold cleanDigit at hh
  choose D hD hC using hh
  let S : Stripe n := fun i => if hi : i ∈ sites n then D i hi else ∅
  have he (i) (hi : i ∈ sites n) : S i = D i hi := dite_eq_left hi
  obtain ⟨u,hu⟩ := ribbon_exists S (fun i hi => (he i hi).symm ▸ hD i hi)
  refine ⟨u,?_⟩
  intro z hz hz' i hi
  have hc := hC i hi
  rw [local_eq hn (mem_sites.mp hi) hz hz',tune,dite_eq_left hi] at hc
  rw [screen,hu i hi,he i hi,adjust,address_eq hn hz hz']
  exact hc

/-- Solve the second body band after fixing the first. Its own low
portion supplies the remainder of the key; only then set the high phases. -/
lemma duo (hn : Mature n) {X X' : First n}
    (hx : Attend (blank n) (lo n) (place n) X)
    (hx' : Attend (blank n) (lo n) (place n) X') (Z : Second n) :
    ∃ (Y Y' : Second n) (u v : Mark n), Listed u X Y ∧ Listed v X' Y' ∧ Y+Y'=Z := by
  have ha := hn.tip_end
  have hb := hn.cove_edge
  have he : cove n-tip n+(edge n-cove n) = edge n-tip n := by omega
  obtain ⟨U,U',hu,hu',huu⟩ := attend_cover hn (blank n) (blank n) (Segment.lower hn)
    (bot (cove n-tip n) Z)
  let k : Key n := (X,U)
  let k' : Key n := (X',U')
  obtain ⟨V,V',hv,hv',hvv⟩ := attend_cover hn (tune n k) (tune n k') (Segment.upper hn)
    (top (cove n-tip n) (edge n-cove n) Z - pass U U')
  let Y : Second n := Splice.join (edge n-tip n) U V
  let Y' : Second n := Splice.join (edge n-tip n) U' V'
  have hy : Attend (tune n (address n X Y)) (tip n) (edge n) Y := by
    rw [show address n X Y = k from Prod.ext rfl (bot_join he U V)]
    exact attend_join hn ha hb hn.align_cove hn.align_edge (low_attend hn hu k) hv
  have hy' : Attend (tune n (address n X' Y')) (tip n) (edge n) Y' := by
    rw [show address n X' Y' = k' from Prod.ext rfl (bot_join he U' V')]
    exact attend_join hn ha hb hn.align_cove hn.align_edge (low_attend hn hu' k') hv'
  obtain ⟨u,hu⟩ := issue hn hx hy
  obtain ⟨v,hv⟩ := issue hn hx' hy'
  exact ⟨Y,Y',u,v,hu,hv,join_sum he huu hvv⟩

end Erdos749.Narrows
