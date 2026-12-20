import Erdos749.DialPaint

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {T : ℕ} {S : Finset ι}
variable {L : ι → Finset Ω} {c : Fin T} {a : ι}

lemma loss_step (ha : a ∈ S) (hs : (L a).card ≤ 128) (c : Fin T) :
    ((lost L c S).card:ℝ) ≤
      exp (-(1/(T:ℝ)^128)) * (lost L c (Rest S L a)).card := by
  let A := lost L c (Rest S L a)
  let B := lost L c S
  have ht : 0 < T := lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have he : B ⊆ A := by
    intro f hf
    apply lost_mem.mpr
    rintro ⟨b,hb,hg⟩
    exact lost_mem.mp hf ⟨b,(mem_filter.mp hb).1,hg⟩
  have hh : A.card ≤ (A.card-B.card)*T^128 :=
    (saved ha L c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht hs))
  have hr := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_mul,Nat.cast_sub (card_le_card he),Nat.cast_pow] at hr
  have hu := (div_le_iff₀ (by positivity : 0 < (T:ℝ)^128)).mpr hr
  calc
    _ ≤ (-(1/(T:ℝ)^128)+1) * (A.card:ℝ) := by
      change (B.card:ℝ) ≤ _
      simp only [div_eq_mul_inv] at hu ⊢
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)

lemma loss_bound (hs : ∀ i ∈ S, (L i).card ≤ 128)
    (hu : ∀ z, (S.filter fun i => z ∈ L i).card ≤ 2) (c : Fin T) :
    ((lost L c S).card:ℝ) ≤
      exp (-(S.card:ℝ)/(257*T^128)) * Fintype.card (Ω → Fin T) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
    · simp [h,lost]
    have ht : 0 < T := lt_of_le_of_lt (by omega : 0 ≤ c.val) c.isLt
    have hh := ih (Rest S L a) (rest_lt ha L) (fun _ hw => hs _ (mem_filter.mp hw).1)
      (fun z => le_trans (card_le_card (filter_subset_filter _ (filter_subset ..))) (hu z))
    apply (loss_step ha (hs a ha) c).trans
    apply (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans
    rw [← mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr
    have he : (S.card:ℝ) ≤ (Rest S L a).card + 257 := by exact_mod_cast rest_size ha hs hu
    field_simp
    linarith

theorem painting (hs : ∀ i ∈ S, (L i).card ≤ 128)
    (hu : ∀ z, (S.filter fun i => z ∈ L i).card ≤ 2) (c : Fin T) :
    Safe (fun f => ∃ a ∈ S, Win L c a f) (exp (-(S.card:ℝ)/(257*T^128))) := by
  let _ : Nonempty (Fin T) := ⟨c⟩
  unfold Safe
  rw [prob_count,div_le_iff₀ (by positivity)]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (loss_bound hs hu c)
  intro f hh
  apply lost_mem.mpr
  simp only [mem_filter] at hh
  exact hh.2

end Erdos749.Dial
