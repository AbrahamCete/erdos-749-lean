import Erdos749.CedarShifts

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Serial pricing survives all the translations on the common prefix. -/

theorem head_count (h : Frame T S d a) (hc : P.Pricing T S a (g T.n) (g S.n))
    (ht : Fixed W (P.demand T S g f t))
    (hT : ∀ i < a, ∀ j ∈ T.active, i ∈ T.band j → d ≤ j)
    (hS : ∀ i < a, ∀ j ∈ S.active, i ∈ S.band j → d ≤ j) :
    (W.image (clip 0 a)).card ≤ P.prefixCap := by
  apply (Canopy.serial h.cut (h.stop.trans h.le) _).trans (P.total T S a)
  intro u hu V hv he
  apply hc u hu t V
  intro x hx y hy
  apply Leaf.take_ext.mpr
  intro i hi
  obtain ⟨hl,ha⟩ := before_iff.mp hu
  have hh := hi.2.trans_le (h.cut u hl ha)
  have he' := he _ hx _ hy
  have e1 : P.rise T T.active f x i = P.rise T T.active f y i := by
    apply P.rise_same
    intro j hj hw
    have hj' := hT i hh j hj hw
    rw [P.pin_early he' (guarded hl hi hj hw (h.base.trans hj') (by have := h.close;omega))]
  have e2 : P.rise S S.active f (t-x) i = P.rise S S.active f (t-y) i := by
    apply P.rise_same
    intro j hj hw
    have hj' := hS i hh j hj hw
    rw [P.pin_early (Canopy.sub_initial he' t) (guarded hl hi hj hw (h.base.trans hj')
      (by have := (Shell.active_info hj).1.pos;omega))]
  have he'' := ht x (hv hx) y (hv hy)
  rw [P.demand_sum,P.demand_sum] at he''
  have hy' := congrFun he'' i
  simp only [Pi.add_apply,e1,e2,add_left_inj] at hy'
  exact hy'

lemma Plan.Valid.diagonal (h : P.Valid g) (hp : 2 < p)
    (hw : W ⊆ words p S.n) (ht : Fixed W (P.demand S S g f t)) :
    W.card ≤ P.prefixCap := by
  have hh : W.image (clip 0 S.n) = W :=
    (image_congr (g:=id) (fun _ hx => clip_self (hw hx))).trans image_id
  have hn : Near S S := ⟨le_rfl,by have := S.bp;omega⟩
  rw [← hh]
  exact head_count hn.frame (h.self hp S) ht
    (fun _ _ _ hj _ => (Shell.active_info hj).2.1)
    (fun _ _ _ hj _ => (Shell.active_info hj).2.1)

theorem Plan.Valid.head (h : P.Valid g) (hf : Far T S s)
    (ht : Fixed W (P.demand T S g f t)) :
    (W.image (clip 0 (P.pivot T s))).card ≤ P.prefixCap :=
  head_count (P.bridge hf).toFrame (h.pricing hf) ht
    (fun _ hi _ hj hx => P.before_band hf le_rfl hj hx hi)
    (fun _ hi _ hj hx => P.before_band hf hf.lt.le hj hx hi)

end Erdos749.Cedar
