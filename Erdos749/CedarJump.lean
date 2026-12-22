import Erdos749.CedarPair
import Erdos749.DeltaBill

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Locate the last excursion above each chosen relative threshold. -/

variable {A B : Finset ℕ}

lemma chunk_pos (r : ℕ) (A : Finset ℕ) (t : ℕ) (hx : 0 < x) :
    0 < chunk r A t x :=
  prod_pos fun _ _ => by omega

lemma bump (hr : 0 < r) (ha : A ⊆ range r)
    (hh : ∀ a ∈ A, 4*r*d ≤ r^10*(a-t)+x) :
    3*chunk r A t (x+d) ≤ 4*chunk r A t x := by
  let p := 4*r
  have hp : 0 < p := by unfold p; omega
  have he (a) (ha' : a ∈ A) :
      (p-1) * (r^10*(a-t)+(x+d)) ≤ p*(r^10*(a-t)+x) := by
    have hh' : p*d ≤ r^10*(a-t)+x := hh a ha'
    rw [Nat.sub_mul,one_mul]
    exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
  have hc : A.card ≤ r := (card_le_card ha).trans_eq (card_range _)
  have hg : 3*p^A.card ≤ 4*(p-1)^A.card :=
    Delta.discount hp (by unfold p; omega)
  have hw := prod_le_prod he
  rw [prod_mul_distrib,prod_const,prod_mul_distrib (f := fun _ => p),prod_const] at hw
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp A.card)
  unfold chunk
  calc
    _ = 3*p^A.card * (∏ a ∈ A, (r^10*(a-t)+(x+d))) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hg
    _ ≤ _ := by rw [mul_assoc]; exact (Nat.mul_le_mul_left 4 hw).trans_eq (by ring)

lemma leap (ht : t ∈ A) : 2*chunk r A t x ≤ chunk r A t (2*x) := by
  unfold chunk
  rw [← mul_prod_erase _ _ ht,← mul_prod_erase _ (fun a => (r^10*(a-t)+2*x)) ht,
      Nat.sub_self,mul_zero,zero_add,zero_add,← mul_assoc]
  exact Nat.mul_le_mul_left _ (prod_le_prod fun _ _ => by omega)

lemma exposed (h : Pair r R A B t) (hr : 4 ≤ r) :
    ∃ x, r^5 ≤ x ∧ ¬ Flat 4 (chunk r A t x) (chunk r B t x) := by
  by_contra! hf
  let x := r^5
  have hp : 0 < r := by omega
  have hx : 0 < x := by unfold x; positivity
  have hh (a) (ha : a ∈ B) : 4*r*x ≤ r^10*(a-t)+x := calc
    _ ≤ r*r*r^5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)
    _ = r^7 := by ring
    _ ≤ r^10 := Nat.pow_le_pow_right hp (by decide)
    _ ≤ r^10*(a-t) := Nat.le_mul_of_pos_right _ (by have := h.lt a ha; omega)
    _ ≤ _ := Nat.le_add_right _ _
  have h1 := (hf x le_rfl).2
  have h2 := (hf (2*x) (by change x ≤ _; omega)).1
  norm_num at h1 h2
  have h3 := bump hp h.right hh
  rw [← two_mul] at h3
  have h4 := leap (r:=r) (x:=x) h.mem
  have h5 := chunk_pos r A t hx
  omega

lemma Flat.weak (hf : Flat j u v) (hi : i ≤ j) : Flat i u v := by
  have hh (a b) (h : 2^j*a ≤ (2^j+1)*b) : 2^i*a ≤ (2^i+1)*b := by
    rw [add_one_mul] at *
    rcases le_total a b with hab|hab
    · exact (Nat.mul_le_mul_left _ hab).trans (Nat.le_add_right _ _)
    · have hw := Nat.mul_le_mul_right (a-b) (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
      rw [Nat.mul_sub,Nat.mul_sub] at hw
      omega
  exact ⟨hh _ _ hf.1,hh _ _ hf.2⟩

lemma excursion (h : Pair r R A B t) (hr : 4 ≤ r) (hi : 4 ≤ i) (hi' : i ≤ R) :
    ∃ x, r^5 ≤ x ∧ x < r^15 ∧ ¬ Flat i (chunk r A t x) (chunk r B t x) ∧
      ∀ y, x < y → Flat i (chunk r A t y) (chunk r B t y) := by
  let F y := Flat i (chunk r A t y) (chunk r B t y)
  obtain ⟨u,hu,hu'⟩ := exposed h hr
  have hh (v) (hv : r^15 ≤ v) : F v := (h.close _ hv).weak hi'
  have hn : ¬ F u := fun h => hu' (h.weak hi)
  have hw : u ≤ r^15 := le_of_not_ge (fun hu => hn (hh _ hu))
  let x := Nat.findGreatest (fun v => ¬ F v) (r^15)
  have hx : ¬ F x := Nat.findGreatest_spec (P := fun v => ¬ F v) hw hn
  refine ⟨x,hu.trans (Nat.le_findGreatest (P := fun v => ¬ F v) hw hn),lt_of_not_ge (fun hx' => hx (hh _ hx')),
    hx,fun y hy => ?_⟩
  rcases le_total (r^15) y with hw'|hw'
  · exact hh _ hw'
  · exact not_not.mp (Nat.findGreatest_is_greatest hy hw')

end Erdos749.Cedar
