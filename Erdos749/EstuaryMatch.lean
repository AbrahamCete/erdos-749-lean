import Erdos749.EstuaryRead

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

/-- The first body target is fixed and the second depends on the
particular first split, but neither depends on the chosen marks. -/
def shoreWord (z : Word n) := bot (tip n) (bot (Narrows.edge n) z)

def request₁ (z : Word n) : First n := aim (inner n) (shoreWord z)

def handPass (z : Word n) (X Y : First n) : ℕ :=
  (physical (inner n) (shoreWord z) X Y (Mature.lo_pos (n:=n))).choose

def request₂ (z : Word n) (X Y : First n) : Second n :=
  top (tip n) (Narrows.edge n-tip n) (bot (Narrows.edge n) z) - handPass z X Y

def mate (z : Word n) : Bodies n ≃ Bodies n where
  toFun x := (request₁ z-x.1, request₂ z x.1 (request₁ z-x.1) - x.2)
  invFun y := (request₁ z-y.1, request₂ z (request₁ z-y.1) y.1 - y.2)
  left_inv x := by simp
  right_inv y := by simp

lemma mate_first (z : Word n) (x : Bodies n) : x.1+(mate z x).1=request₁ z := by
  change _ + (_ - _) = _
  abel

lemma mate_second (z : Word n) (x : Bodies n) :
    x.2+(mate z x).2=request₂ z x.1 (mate z x).1 := by
  change _ + (_ - _) = _
  abel

def go (hn : Mature n) (σ : Table n) (z : Word n) : Credits n ≃ Credits n :=
  ((decode hn σ).symm.trans (mate z)).trans (decode hn σ)

lemma go_read (hn : Mature n) (σ : Table n) (z : Word n) (x : Bodies n) :
    go hn σ z (readout σ x) = readout σ (mate z x) := by
  change decode hn σ (mate z ((decode hn σ).symm (decode hn σ x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma sum_bot {x y u v : Word m} (he : x+y=u+v) (hi : i ≤ m) (hl : bot i x=bot i u) :
    bot i y=bot i v := by
  have hh := congrArg (bot i) he
  rwa [bot_sum hi,bot_sum hi,hl,add_right_inj] at hh

lemma sum_eq {x y u v : Word m} (he : x+y=u+v) (hi : i+w ≤ m) (hl : bot i x=bot i u) :
    digit i w x.val + digit i w y.val = digit i w u.val + digit i w v.val := by
  have hh := congrArg (top i w) he
  rw [top_sum hi,top_sum hi,sum_bot he (by omega) hl,hl,add_left_inj] at hh
  exact hh

end Erdos749.Estuary
