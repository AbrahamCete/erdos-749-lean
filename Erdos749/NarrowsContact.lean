import Erdos749.NarrowsScreen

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

variable {E Y Z : Finset ℕ} {uₙ : Mark n} {vₗ : Mark l} {V : Word n}
variable {σ : Table n} {τ : Table l}

lemma based_cap {A B : Finset (Word w)}
    (hn : Mature n) (hl : Mature l) (hu : Based n w A) (hv : Based l w B)
    (hw : basePitch n ≤ w) (hv' : basePitch l ≤ w) :
    Bound A B (if tone n = tone l then 2 else 1) := by
  obtain ⟨U,hU,a,ha⟩ := hu
  obtain ⟨V,hV,b,hb⟩ := hv
  intro Z
  apply le_trans _ (guide_cap hn hl hw hv' hU hV (Z-a-b))
  apply card_le_card_of_injOn (· - a)
  · intro x hx
    obtain ⟨hx,hy⟩ := mem_meet.mp hx
    apply mem_meet.mpr
    rw [show Z-a-b-(x-a)=Z-x-b by abel]
    exact ⟨ha _ hx,hb _ hy⟩
  exact fun _ _ _ _ he => sub_left_inj.mp he

lemma contact_core {A : Finset (Word w)} {B : Finset (Word v)}
    (hn : Mature n) (hl : Mature l) (h : i+w ≤ n)
    (hu : Based n w A) (hv : Based l v B)
    (hw : basePitch n ≤ w) (hv' : basePitch l ≤ v)
    (a : Turn w) (b : Turn v) (he : v=w) (hf : Fixed i Y)
    (hx : ∀ y ∈ Y, digit i w (V-y).val ∈ shift A a)
    (hy : ∀ y ∈ Y, digit i v y ∈ shift B b) :
    (Y.image (digit i w)).card ≤ fare n l := by
  subst v
  rcases Y.eq_empty_or_nonempty with hY|⟨y,hy'⟩
  · simp [hY]
  let Z := top i w V - (pass (y:Word i) (bot i V-y) : Word w)
  have hc := shift_cap (based_cap hn hl hu hv hw hv') a b Z
  rw [mixed_symm] at hc
  apply le_trans _ hc
  apply card_le_card
  intro _ hk
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hk
  apply meet_plus (hy _ hx') (hx _ hx')
  rw [sum_digit h,show (x:Word i) = (y:Word i) from hf x hx' y hy']

lemma contact (hn : Mature n) (hl : Mature l) (hi : Match l n i) (ha : Aligned n i)
    (hf : Fixed i Y) (a : Turn (grain n i)) (b : Turn (grain l i))
    (hx : ∀ y ∈ Y, digit i (grain n i) (V-y).val ∈ shift (ribbon n uₙ i) a)
    (hy : ∀ y ∈ Y, digit i (grain l i) y ∈ shift (ribbon l vₗ i) b) :
    (Y.image (digit i (grain n i))).card ≤ fare n l := by
  have hn' : Site n i := ⟨hi.2.1,ha⟩
  have hl' : Site l i := ⟨hi.1,hi.aligned.mpr ha⟩
  exact contact_core hn hl (hn'.right hn) (ribbon_mem hn _ (mem_sites.mpr hn'))
    (ribbon_mem hl _ (mem_sites.mpr hl')) (grain_lb ..) (grain_lb ..) a b hi.2.2 hf hx hy

lemma contact_fixed (hn : Mature n) (hl : Mature l) (hi : Match l n i) (ha : Aligned n i)
    (hf : Fixed i Y) (hx : ∀ y ∈ Y, Seen σ uₙ (V-y).val) (hy : ∀ y ∈ Y, Seen τ vₗ y) :
    (Y.image (digit i (grain n i))).card ≤ fare n l := by
  rcases Y.eq_empty_or_nonempty with hY|⟨y,hy'⟩
  · simp [hY]
  have hn' : i ∈ sites n := mem_sites.mpr ⟨hi.2.1,ha⟩
  have hl' : i ∈ sites l := mem_sites.mpr ⟨hi.1,hi.aligned.mpr ha⟩
  apply contact (V:=V) (uₙ:=uₙ) (vₗ:=vₗ) hn hl hi ha hf
    (adjust σ i hn' (V-y).val) (adjust τ i hl' y)
  · intro x hx'
    have hh := hx x hx' i hn'
    rw [screen_fixed hn _ _ _ (fixed_lower hi.2.1.lt.le V (hf _ hx' _ hy'))] at hh
    exact hh
  intro x hx'
  have hh := hy x hx' i hl'
  rw [screen_fixed hl _ _ _ (hf _ hx' _ hy')] at hh
  exact hh

lemma contact_low (hn : Mature n) (hl : Mature l) (hi : Match l n i) (ha : Aligned n i)
    (hf : Fixed i Y) (ht : n ≤ 2*l) (hu : i < cove n)
    (hx : ∀ y ∈ Y, ∃ σ, Seen σ uₙ (V-y).val) (hy : ∀ y ∈ Y, ∃ τ, Seen τ vₗ y) :
    (Y.image (digit i (grain n i))).card ≤ fare n l := by
  apply contact (V:=V) (uₙ:=uₙ) (vₗ:=vₗ) hn hl hi ha hf 0 0
  · intro y hy'
    obtain ⟨σ,hs⟩ := hx y hy'
    rw [shift_zero]
    exact hs.crop (mem_sites.mpr ⟨hi.2.1,ha⟩) (no_guard hn hu)
  intro y hy'
  obtain ⟨τ,hs⟩ := hy y hy'
  rw [shift_zero]
  exact hs.crop (mem_sites.mpr ⟨hi.1,hi.aligned.mpr ha⟩) (low_unguarded hn hu ht)

end Erdos749.Narrows
