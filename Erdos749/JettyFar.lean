import Erdos749.JettyForecast

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

def earlier (L : ℕ) (F : Fleet K) (n : ℕ) := ∀ l < n, Sealed (F l) L

lemma early_small (ha : l ≤ a) (hy : y ∈ shell (state F l)) :
    y < 17*4^a := (mem_shell.mp hy).1.2.trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) ha))

lemma far_bundle (hn : Mature n) (hF : earlier L F n)
    (hy : ∀ y ∈ Y, ∃ l < n, l ≤ (lane n).b ∧ y ∈ shell (state F l))
    (he : ∀ y ∈ Y, (y:Word (lane n).a) = (U.val:Word (lane n).a))
    (hv : ∀ y ∈ Y, agrees u V y) :
    Y.card ≤ 17 + Foresight.total (rate K) F n n (U,V)*(68*purse n) := by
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

def far (F : Fleet K) (P : Shell n k) (z : Word n) :=
  (before (state F) ((lane n).b+1)).filter fun y : ℕ => z-y ∈ P.store (fabric n)

lemma old_bound (hn : Mature n) (hy : y ∈ far F P z) :
    ∃ l < n, l ≤ (lane n).b ∧ y ∈ shell (state F l) := by
  obtain ⟨l,hl,hy'⟩ := mem_before.mp (mem_filter.mp hy).1
  have he := hn.pitch_cap
  have hp := pitch_pos n
  exact ⟨l,by norm_num at he;omega,by omega,hy'⟩


def highOpts (P : Shell n k) (z : Word n) :=
  (range 18).biUnion fun d =>
    peakAt P (Splice.cut (lane n).b n z.val - (d:Word (n-(lane n).b)))

lemma high_size {B : ℝ} (hd : Scale (lane n) k B) (h : Regular P (office n) L)
    (z : Word n) : (highOpts P z).card ≤ 36*L := by
  apply (card_biUnion_le ..).trans
  apply le_trans (b := ∑ _i ∈ range 18, 2 * L)
  · exact sum_le_sum (fun _ _ => peak_bound hd h (peak_in n) _)
  rw [sum_const,card_range,smul_eq_mul]
  omega

lemma high_mem (hn : Mature n) (hy : y ∈ far F P z) {α : Tags k}
    (h : z-y ∈ P.layer (fabric n) α) :
    (α,(lane n).front (z-y).val) ∈ highOpts P z := by
  obtain ⟨l,_,hl,h'⟩ := old_bound hn hy
  have he := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (early_small hl h')
  obtain ⟨e,he',hh⟩ := cut_sum le_rfl (sum_val z y) (lane n).b
  have hp := P.ticket (fabric n) (i := α) (x := (z-y).val) (by rwa [ZMod.natCast_zmod_val])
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

lemma raw_link {α : Tags k} (h : z-y ∈ P.layer (fabric n) α) :
    z-P.φ α-y ∈ P.raw (fabric n) α := by
  rw [sub_right_comm]
  exact (P.layer_mem _).mp h

end Erdos749.Jetty
