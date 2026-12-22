import Erdos749.ScreeSlope

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}


variable {A : Set ℕ} {α β δ η : ℝ}
lemma swap_cap (A : Set ℕ) (N : ℕ) :
    2*(Erdos749.box (A+A) N).card ≤ (Erdos749.box A N).card*((Erdos749.box A N).card+1) := by
  let f : Sym2 ℕ → ℕ := Sym2.lift ⟨(·+·),Nat.add_comm⟩
  have he : (Erdos749.box (A+A) N).card ≤ (Erdos749.box A N).sym2.card := by
    refine card_le_card_of_surjOn f fun t ht => ?_
    obtain ⟨ht,h⟩ := mem_box.mp ht
    obtain ⟨x,hx,y,hy,he⟩ := Set.mem_add.mp h
    exact ⟨s(x,y),mk_mem_sym2_iff.mpr ⟨mem_box.mpr ⟨by omega,hx⟩,
      mem_box.mpr ⟨by omega,hy⟩⟩,he⟩
  rw [card_sym2,Nat.choose_two_right,Nat.add_sub_cancel,mul_comm] at he
  omega

def tail (A : Set ℕ) (a : ℕ) : Set ℕ := {x | x ∈ A ∧ a ≤ x}

lemma bounded (hc : ∀ᶠ t in atTop, sumRep A t ≤ C) :
    ∃ a : ℕ, ∀ N, height (Erdos749.box (tail A a) N) ≤ C := by
  obtain ⟨a,hs⟩ := eventually_atTop.mp hc
  refine ⟨a, fun N => peak (fun t _ => ?_)⟩
  rcases t.lt_or_ge a with ht|ht
  · rw [sumRep_eq]
    have he : fibers (tail A a) t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have h₁ := (mem_fibers.mp hz).1
      have h₂ : a ≤ z.1 := (mem_fibers.mp hz).2.1.2
      omega
    rw [he]; simp
  refine le_trans ?_ (hs t ht)
  rw [sumRep_eq,sumRep_eq]
  exact card_le_card (fun z hz => mem_fibers.mpr
    ⟨(mem_fibers.mp hz).1,(mem_fibers.mp hz).2.1.1,(mem_fibers.mp hz).2.2.1⟩)

lemma tail_le (A : Set ℕ) (a N : ℕ) :
    (Erdos749.box A N).card ≤ (Erdos749.box (tail A a) N).card + a := by
  have hh : Erdos749.box A N ⊆ Erdos749.box (tail A a) N ∪ range a := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_box.mp hx
    rcases le_or_gt a x with h|h
    · exact mem_union_left _ (mem_box.mpr ⟨h₁,h₂,h⟩)
    · exact mem_union_right _ (mem_range.mpr h)
  simpa only [card_range] using (card_le_card hh).trans (card_union_le ..)

lemma tail_sub (A : Set ℕ) (a N : ℕ) :
    Erdos749.box (tail A a) N ⊆ Erdos749.box A N :=
  fun _ hx => mem_box.mpr ⟨(mem_box.mp hx).1,(mem_box.mp hx).2.1⟩

lemma tail_size (hα : α^2 < 2*(A+A).lowerDensity) (a : ℕ) :
    ∀ᶠ n in atTop, α * 2^n ≤ ((Erdos749.box (tail A a) (4^n)).card:ℝ) := by
  obtain ⟨β,hb,hb'⟩ := exists_between hα
  have hh : α < √β := Real.lt_sqrt_of_sq_lt hb
  have hg := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have he := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 4)).eventually
    (density_margin (S:=A+A) (show β/2 < (A+A).lowerDensity by linarith))
  filter_upwards [he,hg.eventually (eventually_ge_atTop (((a:ℝ)+1)/(√β-α)))] with n hn hu
  let X := ((Erdos749.box A (4^n)).card:ℝ)
  let Y := ((Erdos749.box (A+A) (4^n)).card:ℝ)
  have hy : β/2 * (4:ℝ)^n ≤ Y := by simpa [preCount,Y] using hn
  have hx : 2*Y ≤ X*(X+1) := by unfold Y X; exact_mod_cast swap_cap A (4^n)
  have hx' : 0 ≤ X := Nat.cast_nonneg _
  have hs : √β * 2^n ≤ X+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt ((sq_nonneg _).trans hb.le),← pow_mul 2 n,mul_comm n,
      pow_mul,show (2:ℝ)^2=4 by norm_num]
    linarith
  have ht : X ≤ (Erdos749.box (tail A a) (4^n)).card + (a:ℝ) := by
    unfold X;exact_mod_cast tail_le A a (4^n)
  rw [div_le_iff₀ (by linarith : 0 < √β-α)] at hu
  linarith only [hs,ht,hu]

end Erdos749.Scree
