import Erdos749.ShoalTraffic

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {Y : Finset ℕ} {V : Word n}

def difference (V : Word n) (y : ℕ) := (V-y).val

lemma difference_sum (V : Word n) (y : ℕ) :
    (difference V y : Word n)+y = (V.val:Word n) := Jetty.sum_val ..

lemma difference_low (V : Word n) (h : l ≤ n) (he : (x:Word l)=(y:Word l)) :
    (difference V x : Word l)=(difference V y : Word l) := by
  have hh (t) := cast_down h ((Nat.cast_add (difference V t) t).trans
    (difference_sum V t))
  have hs := (hh x).trans (hh y).symm
  rw [Nat.cast_add,Nat.cast_add,he] at hs
  exact add_right_cancel hs

lemma restore (V : Word n) (ha : a ≤ l) (hb : l ≤ k) (hc : k ≤ b) (hd : b ≤ n)
    (hx : (x:Word l)=(y:Word l)) (hf : x/4^k=y/4^k)
    (hh : Splice.cut a b (difference V x)=Splice.cut a b (difference V y)) :
    x = y := by
  have hl := cast_down ha (difference_low V (hb.trans (hc.trans hd)) hx)
  have he := cast_down hc (cast_ext (ha.trans (hb.trans hc)) hl hh)
  have hu (t) := cast_down (hc.trans hd) ((Nat.cast_add (difference V t) t).trans
    (difference_sum V t))
  have hs := (hu x).trans (hu y).symm
  rw [Nat.cast_add,Nat.cast_add,he] at hs
  have hg := congrArg ZMod.val (add_left_cancel hs)
  rw [ZMod.val_natCast,ZMod.val_natCast] at hg
  exact (Nat.mod_add_div x (4^k)).symm.trans (by rw [hf,hg,Nat.mod_add_div])

lemma divide_again (ha : k ≤ m) (h : x/4^k=y/4^k) :
    Splice.cut m b x = Splice.cut m b y := by
  have hh := congrArg (· / 4^(m-k)) h
  simp only [Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le ha] at hh
  exact congrArg Nat.cast hh

lemma slice_cost {U : Finset (Word (b-a))} (ha : a ≤ l) (hb : l ≤ k) (hc : k ≤ b)
    (hd : b ≤ n) (he : a+d+d=b) (hz : k ≤ a+d ∨ a+d ≤ l)
    (hu : Aperture U) (low : ∀ y ∈ Y, (y:Word l)=x)
    (quot : ∀ y ∈ Y, y/4^k=q)
    (part : ∀ y ∈ Y, Splice.cut a b (difference V y) ∈ U)
    (carry : ∀ y ∈ Y, Splice.cut (a+d) b (difference V y) + Splice.cut (a+d) b y +
        (e:Word (b-(a+d))) = Splice.cut (a+d) b V.val) :
    Y.card ≤ 4 := by
  let f y := Splice.cut a b (difference V y)
  have hi : Set.InjOn f Y := by
    intro y hy z hz h
    exact restore V ha hb hc hd ((low y hy).trans (low z hz).symm)
      ((quot y hy).trans (quot z hz).symm) h
  rcases Y.eq_empty_or_nonempty with h|⟨u,h⟩
  · simp [h]
  rcases hz with hp|hp
  · apply le_trans _ (hu.high d (by omega) (top d d (f u)))
    apply card_le_card_of_injOn f _ hi
    intro y hy
    refine mem_cell.mpr ⟨part y hy,?_⟩
    have hh := (carry y hy).trans (carry u h).symm
    rw [divide_again hp ((quot y hy).trans (quot u h).symm)] at hh
    have ht := add_right_cancel (add_right_cancel hh)
    have hv (r : ℕ) := top_cast (u:=d) (v:=d) (m:=b-a) (by omega) (r/4^a)
    unfold f
    rw [Splice.cut,Splice.cut,hv,hv,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_add]
    unfold Splice.cut at ht
    rw [show b-(a+d)=d by omega] at ht
    exact ht
  apply le_trans _ (hu.low d (by omega) (bot d (f u)))
  apply card_le_card_of_injOn f _ hi
  intro y hy
  refine mem_cell.mpr ⟨part y hy,?_⟩
  dsimp only [f,Splice.cut]
  rw [bot_cast (by omega),bot_cast (by omega)]
  exact cast_top hp (difference_low V (by omega : l ≤ n) ((low y hy).trans (low u h).symm))

end Erdos749.Shoal
