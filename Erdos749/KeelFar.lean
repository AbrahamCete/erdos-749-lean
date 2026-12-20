import Erdos749.KeelForecast

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)

open Jetty (residue low_exact)
variable {z : Word n}

def earlier (L : ℕ) (F : Fleet) (n : ℕ) := ∀ l < n, Sealed (F l) L

lemma early_small (ha : l ≤ a) (hy : y ∈ shell (state F l)) :
    y < 17*4^a := (mem_shell.mp hy).1.2.trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) ha))

lemma far_bundle (hn : Mature n) (hF : earlier L F n)
    (hy : ∀ y ∈ Y, ∃ l < n, l ≤ (lane n).b ∧ y ∈ shell (state F l))
    (he : ∀ y ∈ Y, (y:Word (lane n).a) = (U.val:Word (lane n).a))
    (hv : ∀ y ∈ Y, agrees iₙ V y) :
    Y.card ≤ 17 + Foresight.total rate F n n (U,V)*(68*purse n) := by
  let T := Y.filter fun i => i < 17*4^(lane n).a
  let B (l : ℕ) := Y.filter fun y => (lane n).a < l ∧
    l ≤ (lane n).b ∧ y ∈ shell (state F l)
  have hc : Y ⊆ T ∪ (range n).biUnion B := by
    intro y hh
    obtain ⟨l,hl,hb,hw⟩ := hy _ hh
    rcases le_or_gt l (lane n).a with ha|ha
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,early_small ha hw⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_range.mpr hl,mem_filter.mpr ⟨hh,ha,hb,hw⟩⟩)
  apply (card_le_card hc).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · exact residues T id (U.val:Word (lane n).a) (fun _ _ _ _ h => h)
      (fun _ ht => (mem_filter.mp ht).2) (fun _ ht => he _ (mem_filter.mp ht).1)
  unfold Foresight.total
  rw [sum_mul]
  apply (card_biUnion_le ..).trans
  apply sum_le_sum
  intro l hl
  rcases (B l).eq_empty_or_nonempty with h|⟨y,h⟩
  · rw [h,card_empty];exact Nat.zero_le _
  obtain ⟨_,ha,hb,_⟩ := mem_filter.mp h
  exact far_single hn ha hb (hF _ (mem_range.mp hl))
    (fun _ h' => (mem_filter.mp h').2.2.2)
    (fun _ h' => he _ (mem_filter.mp h').1) (fun _ h' => hv _ (mem_filter.mp h').1)

def far (F : Fleet) (P : Plate n) (z : Word n) :=
  (before (state F) ((lane n).b+1)).filter fun y : ℕ => z-y ∈ store P

lemma old_bound (hn : Mature n) (hy : y ∈ far F P z) :
    ∃ l < n, l ≤ (lane n).b ∧ y ∈ shell (state F l) := by
  obtain ⟨l,hl,hy'⟩ := mem_before.mp (mem_filter.mp hy).1
  have he := hn.pitch_cap
  have hp := pitch_pos n
  exact ⟨l,by norm_num at he;omega,by omega,hy'⟩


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

lemma high_mem (hn : Mature n) (hy : y ∈ far F P z) {α : Mark n}
    (h : z-y ∈ launch P α) :
    (α,(lane n).front (z-y).val) ∈ highOpts P z := by
  obtain ⟨l,_,hl,h'⟩ := old_bound hn hy
  have he := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (early_small hl h')
  obtain ⟨e,he',hh⟩ := cut_sum le_rfl (sum_val z y) (lane n).b
  have hp := ticket (P := P) (iₙ := α) (x := (z-y).val) (by rwa [ZMod.natCast_zmod_val])
  refine mem_biUnion.mpr ⟨y/4^(lane n).b + e,mem_range.mpr (by omega),
    mem_filter.mpr ⟨hp,?_⟩⟩
  rw [Lane.high_val,eq_sub_iff_add_eq,Nat.cast_add,← add_assoc]
  exact hh

def sail (F : Fleet) (P : Plate n) (z : Word n) (t : Mark n × Word (lane n).width) :=
  (far F P z).filter fun y : ℕ =>
    z-y ∈ launch P t.1 ∧ (lane n).front (z-y).val = t.2

lemma sail_count (hn : Mature n) (hF : earlier L F n)
    (t : Mark n × Word (lane n).width) :
    (sail F P z t).card ≤ 17 +
      Foresight.total rate F n n (residue z t.2,z)*(68*purse n) := by
  apply far_bundle (iₙ := t.1) hn hF
  · exact fun _ hh => old_bound hn (mem_filter.mp hh).1
  · exact fun y hh => low_exact z y (mem_filter.mp hh).2.2
  exact fun _ hh => agrees_of (P := P) (mem_filter.mp hh).2.1

def Clear (F : Fleet) (n : ℕ) (b : ℝ) :=
  ∀ t, (Foresight.total rate F n n t : ℝ) ≤ 16*b*√(n:ℝ)

theorem far_count {B b : ℝ} (hb : 0 < b) (hn : Mature n)
    (hd : Scale (lane n) (copies n) B) (hP : Regular (stamp P) (office n) L)
    (hF : earlier L F n) (h : Clear F n b) (z : Word n) :
    ((far F P z).card:ℝ) ≤ (36*L)*(17+16*b*√(n:ℝ)*(68*purse n)) := by
  have he : (far F P z).card ≤ ∑ t ∈ highOpts P z, (sail F P z t).card := by
    apply by_cover
    intro y hy
    obtain ⟨i,hi⟩ := store_mem.mp (mem_filter.mp hy).2
    exact ⟨(i,_),high_mem hn hy hi,mem_filter.mpr ⟨hy,hi,rfl⟩⟩
  apply (Nat.cast_le.mpr he).trans
  rw [Nat.cast_sum]
  let r := 17+16*b*√(n:ℝ)*(68*purse n)
  apply le_trans (b := ∑ _t ∈ highOpts P z, r)
  · apply sum_le_sum
    intro t _
    apply (Nat.cast_le.mpr (sail_count (z := z) hn hF t)).trans
    push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h _) (by positivity))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast high_size hd hP z)
    (by unfold r; positivity)

end Erdos749.Keel
