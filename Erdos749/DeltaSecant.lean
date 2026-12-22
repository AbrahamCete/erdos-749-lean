import Erdos749.DeltaColumn

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Every pair of projective points shares a line from the
cyclic ruler orbit. Only a four-to-three coordinate count is
needed. -/

variable (F : Frame p n) (W : Wheel p n) {x y w a b t : Sky p}

def Through (a w : Sky p) (x : Sky p) (n : ℕ) :=
  ∃ u ∈ cell p n, ∃ v ∈ cell p n, x = w*(u+a*v)

lemma Through.combo (hx : Through a w x n) (hy : Through a w y n)
    {c d : Sky p} (hc : c ∈ cell p n) (hd : d ∈ cell p n) :
    Through a w (c*x+d*y) n := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hx
  obtain ⟨s,hs,t,ht,rfl⟩ := hy
  exact ⟨_,(cell p _).add_mem ((cell p _).mul_mem hc hu) ((cell p _).mul_mem hd hs),
    _,(cell p _).add_mem ((cell p _).mul_mem hc hv) ((cell p _).mul_mem hd ht),by ring⟩

lemma through_ruler (hw : Live n w) (hx : Live n x) (h : Through F.a w x n) :
    W.name w - W.name x ∈ ruler F W := by
  obtain ⟨u,hu,v,hv,he⟩ := h
  have hn : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hh
    exact hx.2 (by rw [he,hh.1,hh.2]; simp)
  let L : Line p n := ⟨u,v,hu,hv,hn⟩
  apply (in_ruler F W).mpr
  refine ⟨L,?_⟩
  change x = w * L.val F at he
  rw [Line.label,he,W.product hw (L.live F),sub_add_eq_sub_sub,sub_self,zero_sub]

lemma crossing (hx : Live n x) (hy : Live n y) (hn : 0 < n) :
    ∃ L T : Line p n, x * L.val F = y * T.val F := by
  obtain ⟨hf,hq⟩ := cell_size p hn
  obtain ⟨hf',hq'⟩ := cell_size p (by omega : 0 < 3*n)
  let := Fintype.ofFinite (cell p n)
  let := Fintype.ofFinite (cell p (3*n))
  let T := cell p n × cell p n × cell p n × cell p n
  let f : T → cell p (3*n) := fun ⟨a,b,c,d⟩ =>
    ⟨x*((a:Sky p)+F.a*b)-y*((c:Sky p)+F.a*d),
      (cell p _).sub_mem ((cell p _).mul_mem hx.1 ((cell p _).add_mem (grow a.property)
        ((cell p _).mul_mem F.hea (grow b.property))))
        ((cell p _).mul_mem hy.1 ((cell p _).add_mem (grow c.property)
          ((cell p _).mul_mem F.hea (grow d.property))))⟩
  have hcard : Fintype.card (cell p (3*n)) < Fintype.card T := by
    unfold T
    simp only [Nat.card_prod,← Nat.card_eq_fintype_card,hq',hq]
    rw [mul_comm 3,pow_mul,show p^n*(p^n*(p^n*p^n)) = (p^n)^3*p^n by ring]
    have := (Fact.out : p.Prime).one_lt
    exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ this hn.ne')
  obtain ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let A := (a : Sky p)-a'
  let B := (b : Sky p)-b'
  let C := (c : Sky p)-c'
  let D := (d : Sky p)-d'
  have ha : A ∈ cell p n := (cell p _).sub_mem a.property a'.property
  have hb : B ∈ cell p n := (cell p _).sub_mem b.property b'.property
  have hc : C ∈ cell p n := (cell p _).sub_mem c.property c'.property
  have hd : D ∈ cell p n := (cell p _).sub_mem d.property d'.property
  have hh : x*(A+F.a*B) = y*(C+F.a*D) := by
    have hg := congrArg Subtype.val he
    dsimp only [f] at hg
    dsimp only [A,B,C,D]
    linear_combination hg
  have hu : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    have hv : C+F.a*D = 0 := (mul_eq_zero.mp
      (show y*(C+F.a*D) = 0 by rw [← hh,h.1,h.2]; simp)).resolve_left hy.2
    have hcd : C = 0 ∧ D = 0 := by
      by_contra! h'
      have hs : C ≠ 0 ∨ D ≠ 0 := or_iff_not_imp_left.mpr fun h => h' (not_not.mp h)
      exact (Line.live F ⟨C,D,hc,hd,hs⟩).2 hv
    exact hne (Prod.ext (Subtype.ext (sub_eq_zero.mp h.1)) (Prod.ext
      (Subtype.ext (sub_eq_zero.mp h.2)) (Prod.ext
        (Subtype.ext (sub_eq_zero.mp hcd.1)) (Subtype.ext (sub_eq_zero.mp hcd.2)))))
  have hv : C ≠ 0 ∨ D ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hx.2 (Line.live F ⟨A,B,ha,hb,hu⟩).2
      (by change x*(A+F.a*B) = 0; rw [hh,h.1,h.2]; simp)
  exact ⟨⟨A,B,ha,hb,hu⟩,⟨C,D,hc,hd,hv⟩,hh⟩

lemma secant (hx : Live n x) (hy : Live n y) (hn : 0 < n) :
    ∃ w, Live n w ∧ Through F.a w x n ∧ Through F.a w y n := by
  obtain ⟨L,T,he⟩ := crossing F hx hy hn
  refine ⟨_,hx.div (T.live F),⟨T.x,T.hx,T.y,T.hy,(div_mul_cancel₀ _ (T.live F).2).symm⟩,
    L.x,L.hx,L.y,L.hy,?_⟩
  change y = x / T.val F * L.val F
  rw [div_mul_eq_mul_div,he,mul_div_cancel_right₀ _ (T.live F).2]

end Erdos749.Delta
