import Erdos749.ShoalShifts

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Dial

/-- Either half of a slab is enough to bound its fibre. -/
structure Aperture (U : Finset (Word w)) : Prop where
  low : ∀ d, d+d=w → ∀ z, (cell U (bot d) z).card ≤ 4
  high : ∀ d, d+d=w → ∀ z, (cell U (top d d) z).card ≤ 4

variable [Fact p.Prime] {k H : ZMod p}

lemma binary (hp : 2*p ≤ 2^w) (h : d+d=w) (x : Point p) :
    (bot d (write w x)).val = x.1.val ∧ (top d d (write w x)).val = x.2.val := by
  have he : 2^w = 4^d := by rw [← h,pow_add,← mul_pow];rfl
  have ha := x.1.val_lt
  have hb := x.2.val_lt
  have hl : x.1.val < 4^d := by omega
  have hh : x.2.val < 4^d := by omega
  rw [write,bot_cast (by omega),top_cast h.le,digits,he,ZMod.val_natCast,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hl,zero_add,ZMod.val_natCast,Nat.mod_eq_of_lt hh]
  exact ⟨rfl,rfl⟩

lemma ray (hp : 2*p ≤ 2^w) (hk : k ≠ 0)
    (a : ZMod p) (e : Word w) : Aperture (Harbor.slide ((patch R k H a).image (write w)) e) := by
  let U := Harbor.slide ((patch R k H a).image (write w)) e
  have mem (x : Word w) (hx : x ∈ U) :
      ∃ u, x = write w (track k H u) + e := by
    obtain ⟨y,hy,hy'⟩ := mem_image.mp (Harbor.mem_slide.mp hx)
    obtain ⟨u,_,rfl⟩ := patched.mp hy
    exact ⟨u,sub_eq_iff_eq_add.mp hy'.symm⟩
  constructor
  · intro j hj z
    have hu : (cell U (bot j) z).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨u,rfl⟩ := mem x (mem_cell.mp hx).1
      obtain ⟨v,rfl⟩ := mem y (mem_cell.mp hy).1
      have hh := (mem_cell.mp hx).2.trans (mem_cell.mp hy).2.symm
      rw [bot_sum (by omega),bot_sum (by omega),add_left_inj] at hh
      have hu := congrArg ZMod.val hh
      rw [(binary hp hj _).1,(binary hp hj _).1] at hu
      have ht := ZMod.val_injective p hu
      change k*u+H=k*v+H at ht
      rw [mul_left_cancel₀ hk (add_right_cancel ht)]
    exact hu.trans (by decide)
  intro j hj z
  let F (x : Word w) := top j j (x-e)
  let Y := cell U (top j j) z
  have hh (t) : (cell Y F t).card ≤ 2 := by
    rcases (cell Y F t).eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    obtain ⟨u,rfl⟩ := mem x (mem_cell.mp (mem_cell.mp hx).1).1
    apply le_trans (card_le_card ?_) (card_le_two
      (a := write w (track k H u) + e) (b := write w (track k H (-u)) + e))
    intro y hy
    obtain ⟨v,rfl⟩ := mem y (mem_cell.mp (mem_cell.mp hy).1).1
    have hz := (mem_cell.mp hy).2.trans (mem_cell.mp hx).2.symm
    simp only [F,add_sub_cancel_right] at hz
    have hu := congrArg ZMod.val hz
    rw [(binary hp hj _).2,(binary hp hj _).2] at hu
    have ht := ZMod.val_injective p hu
    change k*v^2=k*u^2 at ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hk ht) with hh|hh <;> simp [hh]
  let S := (range 2).image fun t : ℕ => z-top j j e-(t:Word j)
  have hc : S.card ≤ 2 := card_image_le.trans (card_range _).le
  apply le_trans _ (Nat.mul_le_mul_right 2 hc)
  apply count_rows Y F S _ (fun t _ => hh t)
  intro x hx
  have ht := top_sum hj.le (x-e) e
  rw [sub_add_cancel,(mem_cell.mp hx).2] at ht
  exact mem_image.mpr ⟨_,mem_range.mpr (pass_lt _ _),by unfold F;rw [ht];abel⟩

end Erdos749.Shoal
