import Erdos749.OctaOrbits

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Octa

/-! The two-orbit row has cost at most μ²/2. For three orbits
the price per centre drops to at most σ² μ, where σ bounds p. -/

variable {a : Coin} {X Y S : V} {n t : ℕ} {σ u : ℝ}

def slice (S X : V) (n t : ℕ) :=
  (four S).filter fun Y => Sweep n X Y ∧ (orbits n X).card = t

lemma generic_cost {k : ℕ} {B : Finset V} (hX : X.card = k)
    (hd : ∀ Y ∈ B, Sweep n X Y → Disjoint X Y) (ha : ∀ i, a.p i ≤ σ) (hs : 0 ≤ σ) (t : ℕ) :
    ∑ Y ∈ B.filter (fun Y => Sweep n X Y ∧ (orbits n X).card = t), wt a Y ≤
      σ^(2*t-k) * Marked.elem (a.prob n) (slots n) (4-t) := by
  have hh (Y) (hy : Y ∈ B.filter (fun Y => Sweep n X Y ∧ (orbits n X).card = t)) :
      added n X Y ∈ powersetCard (4-t) (slots n) ∧
      (fixed n X).card = 2*t-k ∧ Disjoint (fixed n X) (ends n (added n X Y)) ∧
      Y = fixed n X ∪ ends n (added n X Y) := by
    obtain ⟨hy₁,h,rfl⟩ := mem_filter.mp hy
    exact h.decomp hX (hd _ hy₁ h)
  rw [Marked.elem,Finset.mul_sum]
  refine sum_le_sum_of_injOn (added n X) ?_ ?_ ?_ ?_
  · intro Y hy Z hz he
    exact (hh Y hy).2.2.2.trans ((congrArg (fun U => fixed n X ∪ ends n U) he).trans
      (hh Z hz).2.2.2.symm)
  · exact image_subset_iff.mpr fun Y hY => (hh Y hY).1
  · intro Y hY
    obtain ⟨hc,he,hd,hy⟩ := hh _ hY
    have hu := (mem_powersetCard.mp hc).1
    have hp : (∏ i ∈ fixed n X, a.p i) ≤ σ^(2*t-k) := by
      rw [← he,← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => a.pos _) (fun _ _ => ha _)
    calc
      _ = (∏ i ∈ fixed n X, a.p i) * ∏ j ∈ added n X Y, a.prob n j := by
        exact (congrArg (wt a) hy).trans (by rw [wt,prod_union hd,ends_prod hu]; rfl)
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (prod_nonneg fun _ _ => a.prob_pos _ _)
  · exact fun _ _ _ => mul_nonneg (pow_nonneg hs _) (prod_nonneg fun _ _ => a.prob_pos _ _)

lemma slice_cost (hX : X.card = 4) (ha : ∀ i, a.p i ≤ σ) (hs : 0 ≤ σ) (n t : ℕ) :
    ∑ Y ∈ slice S X n t, wt a Y ≤
      σ^(2*t-4) * Marked.elem (a.prob n) (slots n) (4-t) := by
  refine generic_cost (B := four S) (n := n) hX ?_ ha hs t
  exact fun _ hy hn => (hn.balanced.split hX.le (in_four.mp hy).2).2.2

lemma first (a : Coin) (n : ℕ) :
    Marked.elem (a.prob n) (slots n) 1 = a.total n := by
  simpa [Cubic.moment_one] using (Marked.elem_eq a n 1).symm

lemma second (a : Coin) (n : ℕ) :
    Marked.elem (a.prob n) (slots n) 2 ≤ (a.total n)^2/2 := by
  have hm := Marked.elem_eq a n 2
  rw [Cubic.moment_two] at hm
  norm_num [Nat.factorial] at hm
  have hh : 0 ≤ Cubic.powers a 2 n := sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma closed_cost (hX : X.card = 4) (ha : ∀ i, a.p i ≤ σ) (hu : ∀ n, a.total n ≤ u) (n) :
    ∑ Y ∈ slice S X n 2, wt a Y ≤ u^2/2 := by
  have hs := (a.pos 0).trans (ha 0)
  have hc := slice_cost (S := S) hX ha hs n 2
  norm_num at hc
  have hh : 0 ≤ a.total n := sum_nonneg fun _ _ => a.prob_pos _ _
  exact hc.trans ((second _ _).trans (by gcongr; exact hu _))

def few (X : V) := (X ×ˢ X).image fun t => t.1+t.2

lemma partial_cost (hX : X.card = 4) (ha : ∀ i, a.p i ≤ σ) (hu : ∀ n, a.total n ≤ u) :
    ∑ n ∈ few X, ∑ Y ∈ slice S X n 3, wt a Y ≤ 16*(σ^2*u) := by
  have hs := (a.pos 0).trans (ha 0)
  have hc : ((few X).card:ℝ) ≤ 16 := by
    exact_mod_cast card_image_le.trans (show (X ×ˢ X).card ≤ 16 by rw [card_product,hX])
  have hx : 0 ≤ u := (show 0 ≤ a.total 0 from sum_nonneg fun _ _ => a.prob_pos _ _).trans (hu _)
  refine (sum_le_card_nsmul _ _ (σ^2*u) ?_).trans ?_
  · intro n _
    have hh := slice_cost (S := S) hX ha hs n 3
    norm_num [first] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hu n) (sq_nonneg _))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

end Erdos749.Moment.Octa
