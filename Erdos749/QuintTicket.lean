import Erdos749.QuintDirect

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

variable {X Y S T : V} {n i : ℕ} {a : Coin} {δ ε : ℝ} {B : Finset V}

lemma bus_cost (h : Control a δ ε) (hi : i ∈ cores X) :
    ∑ Y ∈ B, bus a δ X i Y ≤ δ*(2-100*δ) := by
  obtain ⟨hi,n,hc⟩ := mem_filter.mp hi
  simp only [bus,← sum_filter]
  let D := B.filter fun Y => shared X Y = {i} ∧ Main (X.erase i) (tail X Y)
  let C := D.image (tail X)
  have he (Y) (hy : Y ∈ D) := (mem_filter.mp hy).2
  have hh (F) (hF : F ∈ C) : Core n F ∧ i ∉ F := by
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hF
    obtain ⟨m,hm,hq⟩ := (he Y hy).2
    rw [hc.1.1.unique hm.1.1 hc.nonempty]
    exact ⟨hq,fun hn => (mem_sdiff.mp hn).2 hi⟩
  have hp := main_bound (X := X.erase i) (B := C) h (fun F hF => ⟨n,hc,(hh F hF).1⟩)
  have hw : ∑ F ∈ C with Crowded (insert i F), wt a F ≤ 5*ε :=
    crowd_cost (n := n) (i := i) h fun F hF =>
      ⟨(hh F (mem_filter.mp hF).1).1,(hh F (mem_filter.mp hF).1).2,(mem_filter.mp hF).2⟩
  have hs : ∑ Y ∈ D, pay a δ X Y = ∑ F ∈ C, wt a F*charge δ (insert i F) := by
    rw [show C = D.image (tail X) from rfl,sum_image
      (slice_inj (A := {i}) (fun Y hY => (he Y hY).1))]
    refine sum_congr rfl fun Y hy => ?_
    have e := tail_cover X Y
    rw [(he Y hy).1,singleton_union] at e
    rw [e,pay]
  rw [hs]
  calc
    _ = (∑ F ∈ C, wt a F)*δ + (∑ F ∈ C with Crowded (insert i F), wt a F)*(7*δ) := by
      rw [Finset.sum_mul,Finset.sum_mul,sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun F hF => ?_
      obtain ⟨f,g⟩ := hh _ hF
      rw [charge,card_insert_of_notMem g,f.2,ite_eq_left (by decide : 4+1 = (5:ℕ))]
      split <;> ring
    _ ≤ _ := by
      have hh' : 5*ε ≤ δ := by nlinarith [h.margin,h.small,h.pos]
      nlinarith [mul_le_mul_of_nonneg_right hp h.pos.le,
        mul_le_mul_of_nonneg_right (hw.trans hh') h.pos.le]

lemma quota (h : Control a δ ε) (hx : X.card ≤ 5) :
    ((cores X).card:ℝ)*δ ≤ charge δ X := by
  have d : ((cores X).card:ℝ) ≤ 5 := by exact_mod_cast (card_filter_le _ _).trans hx
  have he := mul_le_mul_of_nonneg_right d h.pos.le
  unfold charge
  split_ifs with f g
  · linarith [h.pos]
  · have hh : ((cores X).card:ℝ) ≤ 1 := by exact_mod_cast (by unfold Crowded at g; omega :
        (cores X).card ≤ 1)
    linarith [mul_le_mul_of_nonneg_right hh h.pos.le]
  · linarith [h.small]

def bills (a : Coin) (δ : ℝ) (X Y : V) :=
  (direct a δ X Y + ∑ i ∈ cores X, bus a δ X i Y)/2 +
    1000000*(loose_fee a δ X X Y + ∑ i ∈ X, loose_fee a δ (X.erase i) X Y)

lemma purchases (h : Control a δ ε) (hx : X.card ≤ 5) (hb : ∀ Y ∈ B, Y.card ≤ 5) :
    ∑ Y ∈ B, (direct a δ X Y + ∑ i ∈ cores X, bus a δ X i Y) ≤
      charge δ X * (2-40*δ) := by
  rw [sum_add_distrib,sum_comm (s := B) (t := cores X)]
  have he := sum_le_sum (s := cores X) (fun i hi => bus_cost (B := B) h hi)
  rw [sum_const,nsmul_eq_mul] at he
  apply (add_le_add (direct_cost (X := X) h hb) he).trans
  split
  next f =>
    have hz : cores X = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hi,_,g⟩ := mem_filter.mp hi
      have := g.2
      rw [card_erase_of_mem hi,f] at this
      contradiction
    simp [hz,charge,f]
  · rw [zero_add,← mul_assoc]
    exact mul_le_mul (quota h hx) (by linarith [h.pos]) (by linarith [h.small])
      (h.pos.le.trans (weights h X).1)

lemma bill_bound (h : Control a δ ε) (hx : X.card ≤ 5) (ha : wt a X ≠ 0)
    (hb : ∀ Y ∈ B, Y.card ≤ 5) :
    (∑ Y ∈ B, bills a δ X Y) + δ^2 ≤ charge δ X * blank a X := by
  unfold bills
  rw [sum_add_distrib,← sum_div,← Finset.mul_sum,sum_add_distrib (s := B)
    (f := loose_fee a δ X X),sum_comm (s := B) (t := X)]
  have he (i) : wt a (X.erase i) ≠ 0 :=
    ne_of_gt ((lt_of_le_of_ne (wt_pos a X) ha.symm).trans_le (down a (erase_subset _ _)))
  have ht := sum_le_sum (s := X) fun i _ =>
    loose_cost (B := B) h hx ((card_le_card (erase_subset i X)).trans hx) (he i)
  rw [sum_const,nsmul_eq_mul] at ht
  have hs : (X.card:ℝ) ≤ 5 := by exact_mod_cast hx
  have hm := ht.trans (mul_le_mul_of_nonneg_right hs (by linarith [h.positive]))
  have hf : 1-5*δ ≤ blank a X := by
    have hh : (1-δ)^5 ≤ blank a X := by
      apply (pow_le_pow_of_le_one (by linarith [h.small]) (by linarith [h.pos]) hx).trans
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => by linarith [h.small])
        (fun i _ => by linarith [h.tiny i,show δ^2 ≤ δ by nlinarith [h.small,h.pos]])
    have q := one_add_mul_le_pow (show (-2:ℝ) ≤ -δ by linarith [h.small]) 5
    norm_num at q
    linarith
  have hg := (weights h X).1
  linarith only [hm,loose_cost (B := B) h hx hx ha,h.margin,h.positive,
    purchases h hx hb,mul_le_mul_of_nonneg_left hf (h.pos.le.trans hg),
    mul_le_mul_of_nonneg_left hg h.pos.le]

end Erdos749.Moment.Quint
