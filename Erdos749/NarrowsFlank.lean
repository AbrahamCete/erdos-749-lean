import Erdos749.NarrowsBroker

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

open Shoal (difference difference_sum slice_cost)

/-- The unobserved suffix lies in one half of a single binary patch. -/
lemma flank (hn : Mature n) (sl : Start l) (hi : i ∈ sites n) (_ha : i ≤ l)
    (hu : l < i+grain n i) :
    l+run l ≤ i+grain n i ∧
    (l+run l ≤ i+grain n i/2 ∨ i+grain n i/2 ≤ l) := by
  have hh := twice_run hn i
  have hd : run n ∣ grain n i/2 := by
    obtain ⟨k,hk⟩ := hh
    rw [hk,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    exact dvd_mul_right ..
  have hg := mem_sites.mp hi
  have hb : run l ∣ grain n i/2 := (run_dvd (hu.le.trans (hg.right hn))).trans hd
  have hc : run l ∣ grain n i := by
    rw [← half_eq hn i]
    exact dvd_add hb hb
  have he := hc.trans hg.2
  refine ⟨step sl (dvd_add he hc) hu,?_⟩
  rcases le_or_gt (i+grain n i/2) l with h|h
  · exact Or.inr h
  exact Or.inl (step sl (dvd_add he hb) h)

lemma lift_part {U : Finset (Word w)}
    (ha : i ≤ l) (hb : l ≤ k) (hc : k ≤ i+w) (hd : i+w ≤ n)
    (he : d+d=w) (hz : k ≤ i+d ∨ i+d ≤ l)
    (hu : Shoal.Aperture U) (low : ∀ y ∈ Y, (y:Word l)=x)
    (quot : ∀ y ∈ Y, y/4^k=q)
    (part : ∀ y ∈ Y, digit i w (difference V y) ∈ U)
    (carry : ∀ y ∈ Y, Splice.cut (i+d) (i+w) (difference V y) + Splice.cut (i+d) (i+w) y +
      (e:Word (i+w-(i+d))) = Splice.cut (i+d) (i+w) V.val) : Y.card ≤ 4 := by
  have ht : ∀ (v : ℕ), v = i+w-i → ∀ T : Finset (Word v), Shoal.Aperture T →
      (∀ y ∈ Y, digit i v (difference V y) ∈ T) → Y.card ≤ 4 := by
    rintro _ rfl T hT hp
    exact slice_cost ha hb hc hd (by omega) hz hT low quot hp carry
  exact ht w (by omega) U hu part

lemma far_lifts (hn : Mature n) (sl : Start l) (ha : cove n ≤ l) (hu : l < edge n)
    (hy : ∀ y ∈ Y, y ∈ house A R) (hv : ∀ y ∈ Y, Seen (chart n) iₙ (V-y).val) :
    Limit l 64 Y := by
  obtain ⟨i,hi,hb,hh⟩ := high_site hn ha hu
  obtain ⟨hc,hz⟩ := flank hn sl hi hb hh
  have hd := (mem_sites.mp hi).right hn
  let d := grain n i/2
  intro Z hZ hlo
  rcases Z.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  let G (p : ℕ × ℕ) := Z.filter fun y => y/4^(l+run l)=p.1 ∧
    Splice.cut (i+d) (i+grain n i) (difference V y) +
    Splice.cut (i+d) (i+grain n i) y + p.2 =
    Splice.cut (i+d) (i+grain n i) V.val
  apply le_trans _ (show (range 4 ×ˢ range 2).card * 4 ≤ 64 by simp)
  apply by_bound _ _ _ G
  · intro y h
    obtain ⟨e,he,hc⟩ := cut_sum hd (difference_sum V y) (i+d)
    have hh := (extent (hy y (hZ h))).2
    rw [pow_succ,mul_comm] at hh
    exact ⟨(_,e),mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul
      (by positivity)).mpr hh),mem_range.mpr he⟩,mem_filter.mpr ⟨h,rfl,hc⟩⟩
  intro p _
  have hop : Shoal.Aperture (screen (chart n) iₙ i hi (V-x).val) :=
    shift_open (ribbon_open hn iₙ hi) _
  apply lift_part (k:=l+run l) (x:=x) (q:=p.1) (e:=p.2) (V:=V)
    hb (Nat.le_add_right ..) hc hd (half_eq hn i) hz hop
  · exact fun _ h => hlo _ (mem_filter.mp h).1 _ hx
  · exact fun _ h => (mem_filter.mp h).2.1
  · intro y h
    have hh := (mem_filter.mp h).1
    have he := hv y (hZ hh) i hi
    rw [screen_fixed hn _ _ _ (fixed_lower (hb.trans (hu.le.trans (edge_le _))) V
      (cast_down hb (hlo _ hh _ hx)))] at he
    exact he
  exact fun _ h => (mem_filter.mp h).2.2

end Erdos749.Narrows
