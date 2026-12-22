import Erdos749.ShoalScan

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
    peakAt (stamp P) (Splice.cut (lane n).b n z.val - (d:Word (n-(lane n).b)))

lemma high_size {B : ℝ} (hd : Scale (lane n) (copies n) B) (h : Regular (stamp P) (office n) L)
    (z : Word n) : (highOpts P z).card ≤ 36*L := by
  apply (card_biUnion_le ..).trans
  apply le_trans (b := ∑ _i ∈ range 18, 2 * L)
  · exact sum_le_sum (fun _ _ => peak_bound hd h (peak_in n) _)
  rw [sum_const,card_range,smul_eq_mul]
  omega

lemma high_mem (hy : y < 17*4^(lane n).b) {α : Mark n}
    (h : z-y ∈ launch P α) :
    (α,(lane n).front (z-y).val) ∈ highOpts P z := by
  have he := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hy
  obtain ⟨e,he',hh⟩ := cut_sum le_rfl (sum_val z y) (lane n).b
  have hp := ticket (P := P) (iₙ := α) (x := (z-y).val) (by rwa [ZMod.natCast_zmod_val])
  refine mem_biUnion.mpr ⟨y/4^(lane n).b + e,mem_range.mpr (by omega),
    mem_filter.mpr ⟨hp,?_⟩⟩
  rw [Lane.high_val,eq_sub_iff_add_eq,Nat.cast_add,← add_assoc]
  exact hh

def residue (z : Word n) (w : Word (lane n).width) : Word n :=
  z-((lane n).low w).val

lemma low_exact (z : Word n) (y : ℕ) {w : Word (lane n).width}
    (h : (lane n).front (z-y).val = w) :
    (y:Word (lane n).a) = ((residue z w).val : Word (lane n).a) := by
  subst w
  have hh := (lane n).left.trans (lane n).right
  rw [residue, Lane.low_val]
  change (y:Word (lane n).a) = bot (lane n).a (z-((↑(z-y).val:Word (lane n).a).val:Word n))
  rw [bot_sub hh,bot_cast hh,ZMod.natCast_zmod_val]
  change _ = _ - bot (lane n).a (z-(y:Word n))
  rw [bot_sub hh, bot_cast hh, sub_sub_cancel]

lemma upper_count {B : ℝ} (hd : Scale (lane n) (copies n) B)
    (hP : Regular (stamp P) (office n) L)
    (hb : ∀ y ∈ Y, y < 4*4^(lane n).b)
    (hy : ∀ y ∈ Y, z-y ∈ store P)
    (h : ∀ {i : Mark n} {U : Word n} (Z : Finset ℕ), Z ⊆ Y →
      (∀ y ∈ Z, (y:Word (lane n).a) = (U.val:Word (lane n).a)) →
      (∀ y ∈ Z, agrees i z y) → Z.card ≤ r) : Y.card ≤ 36*L*r := by
  let D := fun t : Mark n × Word (lane n).width => Y.filter fun y : ℕ =>
    z-y ∈ launch P t.1 ∧ (lane n).front (z-y).val = t.2
  apply le_trans _ (Nat.mul_le_mul_right _ (high_size hd hP z))
  apply by_bound _ _ _ D
  · intro y hh
    obtain ⟨i,hi⟩ := store_mem.mp (hy _ hh)
    exact ⟨(i,_),high_mem (by have := hb _ hh; omega) hi,mem_filter.mpr ⟨hh,hi,rfl⟩⟩
  intro t _
  apply h (i := t.1) (U := residue z t.2) _ (filter_subset _ _)
  · exact fun y hh => low_exact z y (mem_filter.mp hh).2.2
  exact fun _ hh => agrees_of (P := P) (mem_filter.mp hh).2.1

theorem far_count {B : ℝ} (hd : Scale (lane n) (copies n) B) (hp : Licensed P L)
    (ha : (lane n).a ≤ l) (hu : l < (lane n).b) (sl : Start l) (hr : Licensed R L)
    (A : Set ℕ) (z : Word n) :
    (traffic A R P z).card ≤ 36*L*(2048*L*purse n) := by
  apply upper_count hd hp.regular _ (fun y hy => (mem_filter.mp hy).2)
  · intro i U Z hz he hv
    exact screened hp.ready ha hu sl hr (fun y hy => (mem_filter.mp (hz hy)).1) he hv
  intro y hy
  exact below sl hu (lane n).right (run_high hp.ready) (mem_filter.mp hy).1

lemma early_count {B : ℝ} (hd : Scale (lane n) (copies n) B) (hp : Licensed P L)
    (hb : ∀ y ∈ Y, y < 4*4^(lane n).a) (hy : ∀ y ∈ Y, z-y ∈ store P) :
    Y.card ≤ 36*L*4 := by
  apply upper_count hd hp.regular _ hy
  · intro i U Z hz he _
    exact residues Z id (U.val:Word (lane n).a) (fun _ _ _ _ h => h)
      (fun _ ht => hb _ (hz ht)) he
  intro y hh
  exact (hb _ hh).trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (lane n).left))

end Erdos749.Shoal
