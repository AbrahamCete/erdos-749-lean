import Erdos749.NarrowsExtension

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

variable {D : Lane n} {P : Packet D k} {A : Finset (Finset (Word D.width))}
    {X : Finset (Word v)} {U : Finset (Word w)}
    {Y : Finset (Word (b-D.b))} {Z : Finset (Word (n-b))}

/-- The extra cut in the low strip is essential: a retiring moving gap
costs half its length in entropy, not its full length. -/
def four (D : Lane n) (b : ℕ) (X : Finset (Word v)) (U : Finset (Word w))
    (Y : Finset (Word (b-D.b))) (Z : Finset (Word (n-b))) :=
  D.cage b (tensor D.a X U) Y Z

def checkFour (P : Packet D k) (b : ℕ) (X : Finset (Word v)) (U : Finset (Word w))
    (Y : Finset (Word (b-D.b))) (Z : Finset (Word (n-b)))
    (x : Word v) (u : Word w) (y : Word (b-D.b)) (z : Word (n-b)) :=
  P.tickets.filter fun q =>
    x - bot v (D.low q.2) ∈ X ∧ u - top v w (D.low q.2) ∈ U ∧
    y - D.mid b q.2 ∈ Y ∧ z - D.endAt b q.2 ∈ Z

lemma test_price {X : Finset (Word D.a)} (ha : D.b ≤ b) (hb : b ≤ n) (hr : ∀ t, (P.query (D.cage b X Y Z) t).card ≤ p) (x : Word D.a) (y : Word (b-D.b)) (z : Word (n-b)) :
    (tests P b X Y Z x y z).card ≤ 4 * p := by
  let f := D.aim b x y z
  have he : (univ : Finset Ports).card = 4 := card_univ.trans port_card
  rw [← he]
  apply by_bound _ _ _ (fun i => P.query (D.cage b X Y Z) (f i))
  · intro w hw'
    obtain ⟨ht,hx,hy,hz⟩ := mem_filter.mp hw'
    obtain ⟨p,hp⟩ := D.aimed ha hb hx hy hz
    exact ⟨p,mem_univ _,mem_filter.mpr ⟨ht,hp⟩⟩
  exact fun _ _ => hr _

lemma four_count (ha : D.b ≤ b) (hb : b ≤ n) (hv : v+w=D.a)
    (hr : ∀ t, (P.query (four D b X U Y Z) t).card ≤ p)
    (x : Word v) (u : Word w) (y : Word (b-D.b)) (z : Word (n-b)) :
    (checkFour P b X U Y Z x u y z).card ≤ 8*p := by
  let f (e : Fin 2) := Splice.join D.a x (u+(e.val:Word w))
  let r := p
  rw [show 8*p = (univ : Finset (Fin 2)).card*(4*r) by
    rw [card_univ,Fintype.card_fin];unfold r;omega]
  apply by_bound _ _ _ (fun i => tests P b (tensor D.a X U) Y Z (f i) y z)
  · intro q hq
    obtain ⟨hp,hx,hu,hy,hz⟩ := mem_filter.mp hq
    let T := Splice.join D.a (x-bot v (D.low q.2)) (u-top v w (D.low q.2))
    have ht : T ∈ tensor D.a X U :=
      (tensor_mem hv).mpr (by rw [bot_join hv,top_join hv];exact ⟨hx,hu⟩)
    obtain ⟨e,he,h⟩ := add_menu hv T (D.low q.2) x u
      (by unfold T;rw [bot_join hv,sub_add_cancel])
      (by unfold T;rw [top_join hv,sub_add_cancel])
    refine ⟨⟨e,he⟩,mem_univ _,mem_filter.mpr ⟨hp,?_,hy,hz⟩⟩
    rw [show f ⟨e,he⟩ = T + D.low q.2 from h.symm,add_sub_cancel_right]
    exact ht
  exact fun _ _ => test_price ha hb hr _ _ _

def pinFour (D : Lane n) (v b : ℕ) (U : Finset (Word w)) (Y : Finset (Word (b-D.b))) :=
  four D b ({0}:Finset (Word v)) U Y {0}

def wideFour (D : Lane n) (v b : ℕ) (U : Finset (Word w)) (Y : Finset (Word (b-D.b))) :=
  four D b (sample v D.bump) U Y (sample (n-b) 0)

lemma pinFour_card (ha : D.b ≤ b) (hb : b ≤ n) (hv : v+w = D.a)
    (hu : U.card ≤ 2^w) (hy : Y.card ≤ 2^(b-D.b)) :
    (pinFour D v b U Y).card ≤ 2^(D.width-v) := by
  rw [pinFour,four,D.cage_size ha hb,tensor_size hv,card_singleton,card_singleton,one_mul,mul_one]
  refine (Nat.mul_le_mul hu hy).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold Lane.width;omega)

lemma wideFour_card (ha : D.b ≤ b) (hb : b ≤ n) (hv : v+w = D.a) (hd : D.bump ≤ v)
    (hu : U.card ≤ 2^w) (hy : Y.card ≤ 2^(b-D.b)) :
    (wideFour D v b U Y).card ≤ 2^(D.width+D.bump) := by
  rw [wideFour,four,D.cage_size ha hb,tensor_size hv,sample_size hd,sample_size (Nat.zero_le _)]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_right _ hy)).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold Lane.width;omega)

end Erdos749.Narrows
