import Erdos749.NarrowsSeparate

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
variable {z : Word n}

def earlier (L : ℕ) (F : Fleet) (n : ℕ) := ∀ l < n, Sealed (F l) L

lemma below (s : Start l) (hlt : l < b)
    (hu : b ≤ n) (hd : run n ∣ b) (hy : y ∈ house A R) :
    y < 4*4^b := by
  have hh := step s ((run_dvd (hlt.le.trans hu)).trans hd) hlt
  rw [mul_comm,← pow_succ]
  exact (extent hy).2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

def highOpts (P : Plate n) (z : Word n) :=
  (range 18).biUnion fun d =>
    peakAt (stamp P) (Splice.cut (desk n).b n z.val - (d:Word (n-(desk n).b)))

lemma high_size {B : ℝ} (hd : Scale (desk n) (copies n) B) (h : Regular (stamp P) (office n) L)
    (z : Word n) : (highOpts P z).card ≤ 36*L := by
  apply (card_biUnion_le ..).trans
  apply le_trans (b := ∑ _i ∈ range 18, 2 * L)
  · exact sum_le_sum (fun _ _ => peak_bound hd h (peak_in n) _)
  rw [sum_const,card_range,smul_eq_mul]
  omega

lemma high_mem (hn : Mature n) (hy : y < 17*4^(desk n).b) {α : Mark n}
    (h : z-y ∈ launch P α) :
    (α,face n (z-y).val) ∈ highOpts P z := by
  have he := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hy
  obtain ⟨e,he',hh⟩ := cut_sum le_rfl (sum_val z y) (desk n).b
  have hp := ticket (P := P) (iₙ := α) (x := (z-y).val) hn (by rwa [ZMod.natCast_zmod_val])
  refine mem_biUnion.mpr ⟨y/4^(desk n).b + e,mem_range.mpr (by omega),
    mem_filter.mpr ⟨hp,?_⟩⟩
  rw [face_high,eq_sub_iff_add_eq,Nat.cast_add,← add_assoc]
  exact hh


lemma upper_count {B : ℝ} (hd : Scale (desk n) (copies n) B) (hp : Licensed P L)
    (hb : ∀ y ∈ Y, y < 4*4^edge n)
    (hy : ∀ y ∈ Y, z-y ∈ store P)
    (h : ∀ {i : Mark n} (Z : Finset ℕ), Z ⊆ Y →
      Same Z (fun y : ℕ => face n (z-y).val) →
      (∀ y ∈ Z, Seen (chart n) i (z-y).val) → Z.card ≤ r) : Y.card ≤ 36*L*r := by
  let D := fun t : Mark n × Face n => Y.filter fun y : ℕ =>
    z-y ∈ launch P t.1 ∧ face n (z-y).val = t.2
  apply le_trans _ (Nat.mul_le_mul_right _ (high_size hd hp.regular z))
  apply by_bound _ _ _ D
  · intro y hh
    obtain ⟨i,hi⟩ := store_mem.mp (hy _ hh)
    exact ⟨(i,_),high_mem hp.ready (by rw [desk_high];have := hb _ hh;omega) hi,
      mem_filter.mpr ⟨hh,hi,rfl⟩⟩
  intro t _
  apply h (i := t.1) _ (filter_subset _ _)
  · exact fun _ ha _ hb => (mem_filter.mp ha).2.2.trans (mem_filter.mp hb).2.2.symm
  exact fun _ hh => (launch_mem.mp (mem_filter.mp hh).2.1).2

theorem far_count {B : ℝ} (hd : Scale (desk n) (copies n) B) (hp : Licensed P L)
    (hu : l < edge n) (sl : Start l) (hr : Licensed R L) (A : Set ℕ) (z : Word n) :
    (traffic A R P z).card ≤ 36*L*(16*stale L n) := by
  apply upper_count hd hp _ (fun y hy => (mem_filter.mp hy).2)
  · intro i Z hz he hv
    let G (p : Receipt) := Z.filter fun y : ℕ =>
      face n (z-y).val + face n y = settle n (face n z.val) p
    rw [← receipts]
    apply by_bound _ _ _ G
    · intro y hy
      obtain ⟨p,hp⟩ := face_sum hp.ready (sum_val z y)
      exact ⟨p,mem_univ _,mem_filter.mpr ⟨hy,hp⟩⟩
    intro p _
    have ht : G p ⊆ Z := filter_subset _ _
    apply separate hp.ready sl hu (fun _ h => (mem_filter.mp (hz (ht h))).1)
      (fun _ h => hv _ (ht h)) _ (he.mono ht) hr
    intro x hx y hy
    have hh := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    rw [show face n (z-x).val = face n (z-y).val from he _ (ht hx) _ (ht hy)] at hh
    exact add_left_cancel hh
  intro y hy
  exact below sl hu (edge_le n) (run_high hp.ready) (mem_filter.mp hy).1

lemma early_count {B : ℝ} (hd : Scale (desk n) (copies n) B) (hp : Licensed P L)
    (hb : ∀ y ∈ Y, y < 4*4^(lane n).a) (hy : ∀ y ∈ Y, z-y ∈ store P) :
    Y.card ≤ 36*L*4 := by
  apply upper_count hd hp _ hy
  · intro i Z hz he _
    apply limit_small (n:=(lane n).a) _ (fun _ ht => hb _ (hz ht))
    intro x hx y hy
    rw [hp.ready.low]
    exact flip_low (V:=z) (hp.ready.low_mask.trans (hp.ready.field.trans hp.ready.cove_le))
      (face_lo hp.ready (he x hx y hy))
  intro y hh
  exact (hb _ hh).trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (lane n).left))

end Erdos749.Narrows
