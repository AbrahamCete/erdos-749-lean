import Erdos749.CedarGate

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Coarse rows are constant on a prefix fibre, so subtract them
from the desired output. Only the short zone remains in the test. -/

namespace Plan

variable (P : Plan c)

lemma rise_split (T : Shell c) (s : ℕ) (f : Table p) (x : Tape p) (i : ℕ) :
    P.rise T T.active f x i = P.rise T (T.active \ P.fine T s) f x i
      + P.rise T (P.fine T s) f x i :=
  (sum_sdiff (show P.fine T s ⊆ T.active from filter_subset _ _)).symm

lemma same_bill (h : Far T S s) (he : clip 0 (P.pivot T s) x = clip 0 (P.pivot T s) y)
    (ht : P.demand T S g f t x = P.demand T S g f t y) (i : ℕ) :
    P.dose T S s g t x f i = P.dose T S s g t y f i := by
  have h1 : P.rise T (T.active \ P.fine T s) f x i = P.rise T (T.active \ P.fine T s) f y i := by
    apply P.rise_same
    intro j hj _
    obtain ⟨hl,hh⟩ := mem_sdiff.mp hj
    rw [P.pin_early he (P.coarse h h.lt.le hl hh)]
  have h2 : P.rise S (S.active \ P.fine S s) f (t-x) i =
      P.rise S (S.active \ P.fine S s) f (t-y) i := by
    apply P.rise_same
    intro j hj _
    obtain ⟨hl,hh⟩ := mem_sdiff.mp hj
    rw [P.pin_early (Canopy.sub_initial he t) (P.coarse h le_rfl hl hh)]
  have hh (x : Tape p) : P.demand T S g f t x i =
      P.dose T S s g t x f i + P.rise T (T.active \ P.fine T s) f x i +
        P.rise S (S.active \ P.fine S s) f (t-x) i := by
    rw [demand_sum,Pi.add_apply,Pi.add_apply,dose_eq,P.rise_split T s,P.rise_split S s]
    abel
  have ht' := congrFun ht i
  rwa [hh x,hh y,h1,h2,add_left_inj,add_left_inj] at ht'

lemma pass (h : Far T S s) (he : clip 0 (P.pivot T s) x = clip 0 (P.pivot T s) y)
    (ht : P.demand T S g f t x = P.demand T S g f t y) :
    P.Pass T S s g t (P.dose T S s g t y f) x f :=
  fun i _ => P.same_bill h he ht i

end Plan

end Erdos749.Cedar
