import Erdos749.CoupledChoice

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

/-! Decode a retained vertex. At unequal lengths the same pair of
primary primes cannot appear twice in a fibre after the repair. -/

variable (P : Plan) {k l n : ℕ} {w : P.s.Table} {d : P.Assignment}

lemma from_stock {a : P.s.Point k} (h : a ∈ P.saved w d k) :
    a ∈ P.s.pool k ∧ ∃ t ∈ P.clean w k, P.point d k a.1 t = a := by
  obtain ⟨⟨p,t⟩,hp,rfl⟩ := mem_image.mp (mem_sdiff.mp h).1
  exact ⟨P.point_mem (mem_product.mp hp).1 t,t,(mem_product.mp hp).2,rfl⟩

def tag (w : P.s.Table) (d : P.Assignment) (a : P.s.Point k) :=
  if h : a ∈ P.saved w d k then (P.from_stock h).2.choose else 0

lemma decode {a : P.s.Point k} (h : a ∈ P.saved w d k) :
    P.tag w d a ∈ P.clean w k ∧ P.point d k a.1 (P.tag w d a) = a := by
  rw [tag,dite_eq_left h]
  exact (P.from_stock h).2.choose_spec

def aux (w : P.s.Table) (d : P.Assignment) (u : P.s.Link k l) :=
  (P.tag w d u.1,P.tag w d u.2)

def group (w : P.s.Table) (d : P.Assignment) (k l n : ℕ) :=
  (P.s.links k l).filter fun u => u.1 ∈ P.saved w d k ∧ u.2 ∈ P.saved w d l ∧ P.s.total w u = n

variable {u v : P.s.Link k l}

lemma group_eq (hu : u ∈ P.group w d k l n) (hv : v ∈ P.group w d k l n) :
    P.s.code w u.1 + P.s.code w u.2 = P.s.code w v.1 + P.s.code w v.2 :=
  (mem_filter.mp hu).2.2.2.trans (mem_filter.mp hv).2.2.2.symm

lemma aux_mem (hu : u ∈ P.group w d k l n) : P.aux w d u ∈ P.labels k l :=
  mem_product.mpr ⟨(mem_sdiff.mp (P.decode (mem_filter.mp hu).2.1).1).1,
    (mem_sdiff.mp (P.decode (mem_filter.mp hu).2.2.1).1).1⟩

lemma pair_eq (hu : u ∈ P.group w d k l n) :
    P.pair d k l u.1.1 u.2.1 (P.aux w d u) = u :=
  Prod.ext (P.decode (mem_filter.mp hu).2.1).2 (P.decode (mem_filter.mp hu).2.2.1).2

lemma decode_aux (hl : l ≤ k) (hu : u ∈ P.group w d k l n) (hv : v ∈ P.group w d k l n)
    (he : P.s.raw u = P.s.raw v) :
    P.u.aligned l (P.aux w d u).1 (P.aux w d u).2 (P.aux w d v).1 (P.aux w d v).2 ∧
      P.trouble w k l (P.aux w d u) (P.aux w d v) := by
  obtain ⟨hp,hq⟩ := Prod.mk.inj he
  have hh : P.pair d k l u.1.1 u.2.1 (P.aux w d v) = v := by
    rw [hp,hq]
    exact P.pair_eq hv
  constructor
  · apply P.low_aux (p := u.1.1) (q := u.2.1) (d := d) hl
    rw [P.pair_eq hu,hh]
    exact P.s.low_z hl (P.group_eq hu hv)
  · intro i hi
    have hc := P.s.high_Y (u := u) (v := v) (w := w) (P.group_eq hu hv) i hi
    apply P.high_cancel (p := u.1.1) (d := d) (mem_Ico.mp hi).2
    have h₁ := congrArg (fun z : P.s.Link k l => z.1) (P.pair_eq hu)
    have h₂ := congrArg (fun z : P.s.Link k l => z.1) hh
    dsimp only [pair] at h₁ h₂
    rw [h₁,h₂]
    exact hc

lemma raw_inj (hl : l < k) (hu : u ∈ P.group w d k l n) (hv : v ∈ P.group w d k l n)
    (he : P.s.raw u = P.s.raw v) : u = v := by
  obtain ⟨ha,ht⟩ := P.decode_aux hl.le hu hv he
  have hz : (P.aux w d u).2 = (P.aux w d v).2 := by
    by_contra hn
    have hh := P.damage hl (P.aux_mem hu) (mem_filter.mpr ⟨P.aux_mem hv,ha,hn⟩) ht
    exact (mem_sdiff.mp (P.decode (mem_filter.mp hu).2.1).1).2 hh
  have hq : u.2.1 = v.2.1 := (Prod.mk.inj he).2
  have hh : u.2 = v.2 := by
    change P.tag w d u.2 = P.tag w d v.2 at hz
    exact (P.decode (mem_filter.mp hu).2.2.1).2.symm.trans
      (by rw [hq,hz]; exact (P.decode (mem_filter.mp hv).2.2.1).2)
  have hc := P.group_eq hu hv
  rw [hh] at hc
  exact Prod.ext (P.s.code_inj (P.from_stock (mem_filter.mp hu).2.1).1
    (P.from_stock (mem_filter.mp hv).2.1).1 (Nat.add_right_cancel hc)) hh

end Erdos749.Coupled.Plan
