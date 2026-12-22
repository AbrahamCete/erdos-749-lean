import Erdos749.NarrowsReceipt

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {E Y Z : Finset ℕ} {uₙ : Mark n} {vₗ : Mark l} {V : Word n}
variable {σ : Table n} {τ : Table l}

lemma guided_walk (hl : Mature l) (hn : Mature n) (h : l ≤ n)
    (ht : Short l n ∨ cove n ≤ a)
    (hx : ∀ y ∈ Y, Seen σ uₙ (V-y).val) (hy : ∀ y ∈ Y, Seen τ vₗ y)
    (hf : Same Y (face n)) (hg : Same Y (face l)) :
    Walk l n a l ∅ Y where
  stop i _ _ hm ha := by
    have hh : Site l i := ⟨hm.1,hm.aligned.mpr ha⟩
    rw [← hm.2.2]
    exact hh.right hl
  common _ _ _ hm ha _ hz hs :=
    contact_fixed hn hl hm ha hs (fun _ hw => hx _ (hz hw)) (fun _ hw => hy _ (hz hw))
  single i h₁ h₂ hm _ := by
    by_cases ha : Body l i
    · have hh : ¬ Body n i := by
        intro hb
        apply hm
        rcases ht with ht|ht
        · exact ht.matching hl hn ha hb
        exact Match.after hl hn (ht.trans h₁) h ha hb
      exact fun _ hp _ hq => masked hn (h₂.trans_le h) hh (hf _ hp _ hq)
    exact fun _ hp _ hq => masked hl h₂ ha (hg _ hp _ hq)

lemma near_compare (hl : Mature l) (hn : Mature n) (hs : Short l n)
    (hx : ∀ y ∈ Y, Seen σ uₙ (V-y).val) (hy : ∀ y ∈ Y, Seen τ vₗ y)
    (hf : Same Y (face n)) (hg : Same Y (face l)) (hb : Limit l K Y) :
    Y.card ≤ clash n l * K := by
  simpa only [card_empty,pow_zero,mul_one] using
    (guided_walk hl hn hs.1 (Or.inl hs) hx hy hf hg).price hl hn hb
      (Nat.zero_le _) zero_entry (trivial_low _)

lemma late_compare (hl : Mature l) (hn : Mature n) (h : l ≤ n)
    (hx : ∀ y ∈ Y, Seen σ uₙ (V-y).val) (hy : ∀ y ∈ Y, Seen τ vₗ y)
    (hf : Same Y (face n)) (hg : Same Y (face l)) (hb : Limit l K Y)
    (hp : Fixed (cove n) Y) : Y.card ≤ clash n l * K := by
  rcases le_total (cove n) l with ht|ht
  · simpa only [card_empty,pow_zero,mul_one] using
      (guided_walk hl hn h (Or.inr le_rfl) hx hy hf hg).price hl hn hb ht
        (fun _ => hn.align_cove) hp
  exact (hb Y (Subset.refl _) (hp.crop ht)).trans
    (Nat.le_mul_of_pos_left K (clash_one ..))

lemma stale_compare (hl : Mature l) (hn : Mature n) (hd : Long l n) (hs : Fair σ)
    (hx : ∀ y ∈ Y, Seen σ uₙ (V-y).val) (hy : ∀ y ∈ Y, Seen τ vₗ y)
    (hf : Same Y (face n)) (hg : Same Y (face l)) (hb : Limit l K Y)
    (hu : Same Y fun y => face n (V-y).val)
    (hr : ∀ y ∈ Y, y < 4^(l+run l+1)) :
    Y.card ≤ purse n * (clash n l * K) := by
  let f (y : ℕ) := key n (V-y).val
  apply le_trans _ (Nat.mul_le_mul_right _ (hs.keys hn hl hd hx hy hr))
  apply count_rows Y f _ (fun y hy => mem_image_of_mem _ hy)
  intro k _
  have ht : cell Y f k ⊆ Y := fun _ h => (mem_cell.mp h).1
  apply late_compare hl hn hd.le (fun _ h => hx _ (ht h)) (fun _ h => hy _ (ht h))
    (hf.mono ht) (hg.mono ht) (hb.mono ht)
  intro x ha y hc
  exact flip_low (V:=V) hn.cove_le (low_fixed hn (hu x (ht ha) y (ht hc))
    ((mem_cell.mp ha).2.trans (mem_cell.mp hc).2.symm))

end Erdos749.Narrows
