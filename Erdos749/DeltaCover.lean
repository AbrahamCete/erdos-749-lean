import Erdos749.DeltaArms

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! A p-linear space with p q vectors meets every line in a nonzero
point. This proves coverage directly, including exceptional targets. -/

variable (F : Frame p n) (W : Wheel p n) {x y t w : Sky p}

lemma tiny_home (ht : t ∈ cell p 1) : t ∈ cell p n :=
  cell_grow (one_dvd n) ht

lemma screen_raw (hx : x ∈ cell p n) (ht : t ∈ cell p 1) (hne : x ≠ 0 ∨ t ≠ 0) :
    W.name ((raw p x t).see F.a) ∈ screen F W := by
  have hp := (Fact.out : p.Prime).pos
  by_cases hz : t = 0
  · have hx' := hne.resolve_right (not_not.mpr hz)
    have hh : x^(p-1) ∈ heads p W.hn :=
      mem_image.mpr ⟨x,mem_erase.mpr ⟨hx',mem_pond.mpr hx⟩,rfl⟩
    have hu : (p-1)*(p+1)+1 = p^2 := by
      rw [Nat.sub_mul,one_mul]
      have : p*(p+1) = p^2+p := by ring
      have : 1 ≤ p^2 := by nlinarith
      omega
    have he : raw p x t = (curve p false (x^(p-1))).times x := by
      ext
      · exact (mul_one x).symm
      · exact (show x^p = x * x^(p-1) by rw [← pow_succ',Nat.sub_add_cancel hp])
      simp only [raw,hz,add_zero,curve,Bool.false_eq_true,ite_false,V.times]
      rw [← pow_mul,← pow_succ',hu]
    rw [he,see_scale,W.scale (F.live_curve _ (mem_heads hh)) hx hx']
    exact mem_union_right _ (mem_image_of_mem _ hh)
  have hh : x/t ∈ cell p n := (cell p _).div_mem hx (tiny_home ht)
  have ht' : t^(p^2) = t := by rw [sq,pow_mul,tiny ht,tiny ht]
  have he : raw p x t = (curve p true (x/t)).times t := by
    ext <;> simp only [raw,curve,ite_true,V.times,div_pow,tiny ht,ht'] <;> field_simp
  rw [he,see_scale,W.scale (F.live_curve _ hh) (tiny_home ht) hz]
  exact mem_union_left _ ((mem_piece F W).mpr ⟨_,hh,rfl⟩)

lemma junction (hw : Live n w) (hn : 0 < n) :
    ∃ (x t : Sky p) (L : Line p n), x ∈ cell p n ∧ t ∈ cell p 1 ∧
      (x ≠ 0 ∨ t ≠ 0) ∧ (raw p x t).see F.a = w * L.val F := by
  obtain ⟨hf,hq⟩ := cell_size p hn
  obtain ⟨hf',hq'⟩ := cell_size p (by omega : 0 < 3*n)
  obtain ⟨hf₁,hq₁⟩ := cell_size p (by decide : 0 < 1)
  let := Fintype.ofFinite (cell p n)
  let := Fintype.ofFinite (cell p (3*n))
  let := Fintype.ofFinite (cell p 1)
  let T := cell p n × cell p 1 × cell p n × cell p n
  let f : T → cell p (3*n) := fun ⟨x,t,a,b⟩ =>
    ⟨(raw p (x:Sky p) t).see F.a - w*((a:Sky p) + F.a*b),
      (cell p _).sub_mem (F.big (raw_home x.property (tiny_home t.property)))
        ((cell p _).mul_mem hw.1 ((cell p _).add_mem (grow a.property)
          ((cell p _).mul_mem F.hea (grow b.property))))⟩
  have hcard : Fintype.card (cell p (3*n)) < Fintype.card T := by
    unfold T
    simp only [Nat.card_prod,← Nat.card_eq_fintype_card,hq',hq,hq₁,pow_one]
    rw [mul_comm 3,pow_mul,show p^n*(p*(p^n*p^n)) = (p^n)^3*p by ring]
    have := (Fact.out : p.Prime).one_lt
    exact lt_mul_of_one_lt_right (by positivity) this
  obtain ⟨⟨x,t,a,b⟩,⟨y,u,c,d⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let X := (x : Sky p)-y
  let T' := (t : Sky p)-u
  let A := (a : Sky p)-c
  let B := (b : Sky p)-d
  have hx : X ∈ cell p n := (cell p _).sub_mem x.property y.property
  have ht : T' ∈ cell p 1 := (cell p _).sub_mem t.property u.property
  have ha : A ∈ cell p n := (cell p _).sub_mem a.property c.property
  have hb : B ∈ cell p n := (cell p _).sub_mem b.property d.property
  have hh : (raw p X T').see F.a = w*(A + F.a*B) := by
    have hs := congrArg Subtype.val he
    have hpow (z t : Sky p) (k : ℕ) : (z-t)^(p^k) = z^(p^k)-t^(p^k) :=
      map_sub (orbit p k) _ _
    have h1 (z t : Sky p) : (z-t)^p = z^p-t^p := by simpa using hpow z t 1
    dsimp only [f,V.see,raw] at hs
    dsimp only [X,T',A,B,V.see,raw]
    rw [h1,hpow]
    linear_combination hs
  have hnz : X ≠ 0 ∨ T' ≠ 0 := by
    by_contra! h
    have hp := (Fact.out : p.Prime).pos
    rw [h.1,h.2,raw,V.see] at hh
    simp only [zero_pow hp.ne',zero_pow (by positivity : p^2 ≠ 0),mul_zero,add_zero] at hh
    have hm : A+F.a*B = 0 := (mul_eq_zero.mp hh.symm).resolve_left hw.2
    have hz : A = 0 ∧ B = 0 := by
      by_contra! h'
      have hs : A ≠ 0 ∨ B ≠ 0 := or_iff_not_imp_left.mpr fun h => h' (not_not.mp h)
      exact (Line.live F ⟨A,B,ha,hb,hs⟩).2 hm
    exact hne (Prod.ext (Subtype.ext (sub_eq_zero.mp h.1)) (Prod.ext
      (Subtype.ext (sub_eq_zero.mp h.2)) (Prod.ext
        (Subtype.ext (sub_eq_zero.mp hz.1)) (Subtype.ext (sub_eq_zero.mp hz.2)) )))
  have hs : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    exact (F.live (raw_home hx (tiny_home ht)) (raw_ne (Fact.out : p.Prime).pos hnz)).2
      (by rw [hh,h.1,h.2]; simp)
  exact ⟨X,T',⟨A,B,ha,hb,hs⟩,hx,ht,hnz,hh⟩

theorem cover : Covers (screen F W) (ruler F W) := by
  intro z
  obtain ⟨w,hw,rfl⟩ := W.surj z
  obtain ⟨x,t,L,hx,ht,hne,he⟩ := junction F hw W.hn
  refine ⟨_,screen_raw F W hx ht hne,_,(in_ruler F W).mpr ⟨L,rfl⟩,?_⟩
  rw [he,W.product hw (L.live F),Line.label,add_neg_cancel_right]

end Erdos749.Delta
