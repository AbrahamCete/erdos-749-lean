import Erdos749.NarrowsCage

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

def bite (P : Packet D k) (b : ℕ) (U : Finset (Word w)) (Y : Finset (Word (b-D.b)))
    (x : Word v) (u : Word w) (y : Word (b-D.b)) (z : Word (n-b)) :=
  checkFour P b {0} U Y {0} x u y z

def beach (P : Packet D k) (v b : ℕ) (U : Finset (Word w)) (Y : Finset (Word (b-D.b)))
    (u : Word w) (y : Word (b-D.b)) :=
  P.tickets.filter fun q => u-top v w (D.low q.2) ∈ U ∧ y-D.mid b q.2 ∈ Y

lemma bite_mem {q : Tags k × Word D.width} {x : Word v} {u : Word w}
    {y : Word (b-D.b)} {z : Word (n-b)} :
    q ∈ bite P b U Y x u y z ↔ q ∈ P.tickets ∧ bot v (D.low q.2) = x ∧
    u-top v w (D.low q.2) ∈ U ∧ y-D.mid b q.2 ∈ Y ∧ D.endAt b q.2 = z := by
  simp [bite,checkFour,sub_eq_zero,eq_comm (a:=x),eq_comm (a:=z)]

lemma bite_size (ha : D.b ≤ b) (hb : b ≤ n) (hv : v+w=D.a)
    (hr : ∀ t, (P.query (pinFour D v b U Y) t).card ≤ L)
    (x : Word v) (u : Word w) (y : Word (b-D.b)) (z : Word (n-b)) :
    (bite P b U Y x u y z).card ≤ 8*L :=
  four_count ha hb hv hr x u y z

lemma beach_size (ha : D.b ≤ b) (hb : b ≤ n) (hv : v+w=D.a) (hd : D.bump ≤ v)
    (hr : Regular P A L) (hk : 0 < k)
    (hw : wideFour D v b U Y ∈ A) (u : Word w) (y : Word (b-D.b)) :
    (beach P v b U Y u y).card ≤ 8*L*k*2^(v+(n-b)) := by
  let X := sample v D.bump
  let Z := sample (n-b) 0
  let f (z : Tags k × Word D.width) := (bot v (D.low z.2),D.endAt b z.2)
  let T (t : Word v × Word (n-b)) := checkFour P b X U Y Z t.1 u y t.2
  have hh : (beach P v b U Y u y).card * (X ×ˢ Z).card ≤
      Fintype.card (Word v × Word (n-b))*(8*(L*k*2^D.bump)) := by
    refine shift_count _ _ f T ?_ ?_
    · intro q hq t ht
      obtain ⟨hl,hu⟩ := mem_product.mp ht
      obtain ⟨hp,hq',hv'⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨hp,?_,hq',hv',?_⟩
      · simpa only [Prod.fst_add,f,add_sub_cancel_left] using hl
      · simpa only [Prod.snd_add,f,add_sub_cancel_left] using hu
    intro t
    exact four_count ha hb hv (hr.long hk hw) _ _ _ _
  unfold X Z at hh
  rw [card_product,sample_size hd,sample_size (Nat.zero_le _),add_zero,
    Fintype.card_prod,word_card,word_card] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^(v+D.bump)*2^(n-b))
  apply hh.trans
  rw [show 4^v = (2^v)^2 by rw [← pow_mul,mul_comm,pow_mul]; rfl,
    show 4^(n-b) = (2^(n-b))^2 by rw [← pow_mul,mul_comm,pow_mul]; rfl,
    pow_add,pow_add]
  exact le_of_eq (by ring)

end Erdos749.Narrows
