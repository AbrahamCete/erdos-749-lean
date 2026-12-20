import Erdos749.PageHalf

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Page
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


lemma join_val (h : a+b=m) (u : Word a) (v : Word b) :
    (Splice.join m u v).val = u.val+4^a*v.val := by
  apply ZMod.val_natCast_of_lt
  rw [← h,pow_add]
  have hu := u.val_lt
  have hh := Nat.mul_le_mul_left (4^a) (show v.val+1 ≤ 4^b from v.val_lt)
  rw [mul_add,mul_one] at hh
  omega

def relay (e : ℕ) (u v : Word b) := if 4^b ≤ u.val + v.val + e then 1 else 0

lemma pass_up (h : a+b=m) (x y : Word a) (u v : Word b) :
    pass (Splice.join m x u) (Splice.join m y v) = relay (pass x y) u v := by
  rw [pass,relay]
  rw [join_val h,join_val h,← h,pow_add]
  have hx := (x+y).val_lt
  have hp := pass_formula x y
  have hh : x.val+4^a*u.val+(y.val+4^a*v.val) =
      (x+y).val+4^a*(u.val+v.val+pass x y) := by
    linear_combination hp
  rw [hh]
  by_cases hu : 4^b ≤ u.val + v.val + pass x y
  · rw [ite_eq_left hu]
    exact ite_eq_left ((Nat.mul_le_mul_left _ hu).trans (Nat.le_add_left ..))
  rw [ite_eq_right hu]
  apply ite_eq_right
  have he := Nat.mul_le_mul_left (4^a) (show u.val+v.val+pass x y+1 ≤ 4^b from not_le.mp hu)
  rw [mul_add,mul_one] at he
  omega

variable {D : Lane n}

lemma splice_sum {x y : Word D.width} {u v : Word D.gap} {z : Word n}
    (hl : bot D.a x + bot D.a y = bot D.a (bot D.b z))
    (hm : u+v=top D.a D.gap (bot D.b z) - (pass (bot D.a x) (bot D.a y) : Word D.gap))
    (hu : top D.a (n-D.b) (x+y) = top D.b (n-D.b) z -
      (relay (pass (bot D.a x) (bot D.a y)) u v : Word (n-D.b)) +
      (pass (bot D.a x) (bot D.a y) : Word (n-D.b))) :
    D.splice x u + D.splice y v = z := by
  have he := Nat.add_sub_of_le D.right
  unfold Lane.splice
  apply word_ext he
  · rw [bot_sum D.right,bot_join he,bot_join he]
    apply word_ext D.gap_def
    · rw [bot_sum D.left,bot_join D.gap_def,bot_join D.gap_def,hl]
    rw [top_sum D.gap_def.le,top_join D.gap_def,top_join D.gap_def,bot_join D.gap_def,
      bot_join D.gap_def,hm,sub_add_cancel]
  rw [top_sum he.le,top_join he,top_join he,bot_join he,bot_join he,pass_up D.gap_def]
  rw [top_sum D.width_def.le] at hu
  exact eq_sub_iff_add_eq.mp (add_right_cancel hu)

lemma lift {S T : Finset (Word D.width)} (ha : 0 < D.a) (h : Covers S T)
    {u v : Word D.gap} {z : Word n} (hm : u+v=top D.a D.gap (bot D.b z) -
      (clean (bot D.a (bot D.b z)) : Word D.gap)) :
    ∃ x ∈ flex D.a S, ∃ y ∈ flex D.a T, D.splice x u + D.splice y v = z := by
  let t := bot D.a (bot D.b z)
  let r : Word (n-D.b) := top D.b (n-D.b) z - (relay (clean t) u v:Word (n-D.b)) + clean t
  have hl : D.a ≤ D.width := Nat.le_add_right ..
  obtain ⟨x,hx,y,hy,he,hu⟩ := flex_sum ha hl h (Splice.join D.width t r)
  rw [bot_join D.width_def] at hu
  refine ⟨x,hx,y,hy,splice_sum (D:=D) ?_ ?_ ?_⟩
  · rw [← bot_sum hl,he,bot_join D.width_def]
  · rwa [hu]
  rw [he,top_join D.width_def,hu]

lemma dressed (h : Mature n) (S : Mark n → Finset (Word (lane n).width))
    (hc : ∀ i j, Covers (S i) (S j)) (z : Word n) :
    ∃ i j : Mark n, ∃ x ∈ (lane n).deck (flex (lane n).a (S i)) (sheet n i),
      ∃ y ∈ (lane n).deck (flex (lane n).a (S j)) (sheet n j), x+y=z := by
  let D := lane n
  obtain ⟨i,j,u,hu,v,hv,he⟩ := basis h (top D.a D.gap (bot D.b z) -
    (clean (bot D.a (bot D.b z)) : Word D.gap))
  change Word D.gap at u v
  have ha : 0 < D.a := by rw [show D.a = _ from h.low]; unfold pitch; positivity
  obtain ⟨x,hx,y,hy,hh⟩ := lift (D:=D) ha (hc i j) he
  exact ⟨i,j,_,D.mem_deck.mpr (by rw [D.splice_front,D.splice_body];exact ⟨hx,hu⟩),
    _,D.mem_deck.mpr (by rw [D.splice_front,D.splice_body];exact ⟨hy,hv⟩),hh⟩

end Erdos749.Page
