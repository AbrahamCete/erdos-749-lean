import Erdos749.ShoalCost

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

def span (i : ℕ) := wall (i+1) - wall i

lemma span_eq (i : ℕ) : span i = pitch (wall i) := by
  rw [span,wall_succ,Nat.add_sub_cancel_left]

abbrev Stripe := ∀ i, Finset (Word (span i))

def panel (S : Stripe) (a b : ℕ) : Finset (Word (b-a)) :=
  univ.filter fun z => ∀ i ∈ poles a b,
    Splice.cut (wall i) (wall (i+1)) (4^a*z.val) ∈ S i

open Timber (cut_full)

lemma cut_panel (ha : Edge a) {S : Stripe} :
    Splice.cut a b x ∈ panel S a b ↔
      ∀ i ∈ poles a b, Splice.cut (wall i) (wall (i+1)) x ∈ S i := by
  rw [panel,mem_filter,and_iff_right (mem_univ _)]
  have he (i : ℕ) (hi : i ∈ poles a b) :=
    subcut ((mem_poles ha).mp hi).1 (wall_mono.monotone (Nat.le_succ i))
      ((mem_poles ha).mp hi).2 (cut_full a b (Splice.cut a b x))
  constructor
  · intro h i hi
    rw [← he i hi]
    exact h i hi
  intro h i hi
  rw [he i hi]
  exact h i hi

lemma portion {S T : Stripe} (ha : Edge a) (hc : Edge c) (hl : a ≤ c) (hu : d ≤ b)
    (ht : ∀ i ∈ poles c d, S i ⊆ T i) (h : Splice.cut a b x ∈ panel S a b) :
    Splice.cut c d x ∈ panel T c d := by
  apply (cut_panel hc).mpr
  intro i hi
  obtain ⟨hl',hu'⟩ := (mem_poles hc).mp hi
  exact ht _ hi ((cut_panel ha).mp h i ((mem_poles ha).mpr ⟨hl.trans hl',hu'.trans hu⟩))

lemma split (S : Stripe) (ha : Edge a) (hb : Edge b) (hl : a ≤ b) (hu : b ≤ c) :
    panel S a c = tensor (c-a) (panel S a b) (panel S b c) := by
  ext z
  rw [← cut_full a c z, cut_tensor hl hu, cut_panel ha, cut_panel ha, cut_panel hb]
  constructor
  · intro h
    exact ⟨fun i hi => h i (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans_le (slot_mono hu)⟩),
      fun i hi => h i (mem_Ico.mpr ⟨(slot_mono hl).trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩)⟩
  intro h i hi
  rcases lt_or_ge i (slot b) with h'|h'
  · exact h.1 i (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,h'⟩)
  · exact h.2 i (mem_Ico.mpr ⟨h',(mem_Ico.mp hi).2⟩)

lemma one_wall (S : Stripe) (i : ℕ) : panel S (wall i) (wall (i+1)) = S i := by
  ext z
  rw [← cut_full _ _ z,cut_panel (wall_edge i)]
  simp [poles]
  exact Iff.rfl

lemma blank (S : Stripe) (h : slot a = slot b) : panel S a b = univ := by
  ext
  simp [panel,poles,h]

end Erdos749.Shoal
