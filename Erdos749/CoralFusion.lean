import Erdos749.CoralReturn

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Orchard

structure Arc where
  a : F
  b : F
  c : F
  e : F
deriving Inhabited

def Arc.valid (z : Arc) (m : ℕ) :=
  z.a ∈ cell 3 m ∧ z.b ∈ cell 3 m ∧ z.c ∈ cell 3 m ∧ z.e ∈ cell 3 m ∧
  z.a*z.e ≠ z.b*z.c

def contacts (X Y : Finset F) (z : Arc) :=
  X.filter (fun x => z.c*x+z.e ≠ 0 ∧ frac z.a z.b z.c z.e x ∈ Y)

namespace Rig
variable {p : Pattern d n} {q : Pace} (g : Rig p q)

theorem arcs {X : ℕ → Bool → Finset F} (h : g.Lifted X) :
    ∃ B, ∀ᶠ i in W, ∀ z : Arc, z.valid (q.step i * d) →
      (contacts (X i false) (X i true) z).card ≤ B := by
  refine collect (fun i z => z.valid (q.step i*d))
    (fun i => contacts (X i false) (X i true))
    (fun i => ⟨(X i false).card,fun _ => card_filter_le ..⟩) ?_
  intro z hz
  let a i := (z i).a
  let b i := (z i).b
  let c i := (z i).c
  let e i := (z i).e
  have hn : lift a * lift e ≠ lift b * lift c := by
    rw [← map_mul,← map_mul]
    exact lift_ne.mpr (hz.mono fun _ hi => hi.2.2.2.2)
  have hc := g.projective_small (q.fixed.mpr (hz.mono fun _ hi => hi.1))
    (q.fixed.mpr (hz.mono fun _ hi => hi.2.1))
    (q.fixed.mpr (hz.mono fun _ hi => hi.2.2.1))
    (q.fixed.mpr (hz.mono fun _ hi => hi.2.2.2.1)) hn
  refine ⟨_,hc,?_⟩
  intro x hx
  refine ⟨?_,h false x (hx.mono fun _ hi => (mem_filter.mp hi).1),?_⟩
  · rw [← map_mul,← map_add]
    exact (lift_ne (y := 0)).mpr (hx.mono fun _ hi => (mem_filter.mp hi).2.1)
  · unfold frac
    rw [← map_mul,← map_mul,← map_add,← map_add]
    have he : lift (a*x+b) / lift (c*x+e) = lift ((a*x+b)/(c*x+e)) := (Germ.coe_div ..).symm
    rw [he]
    exact h true _ (hx.mono fun _ hi => (mem_filter.mp hi).2.2)

end Rig

namespace Pattern
variable (p : Pattern d n)

structure Fused (m B : ℕ) (X : Bool → Finset F) : Prop where
  volume : ∀ b, Large m d (X b)
  self : ∀ b, ∀ u ≤ n, ∀ T : F, (reps ((X b).image (p.snap m u)) T).card ≤ B
  arc : ∀ z : Arc, z.valid (m*d) → (contacts (X false) (X true) z).card ≤ B

theorem pooled (q : Pace) :
    ∃ B, ∀ᶠ i in W, ∃ X, p.Fused (q.step i) B X := by
  obtain ⟨g,X,hx,h⟩ := spool p q
  obtain ⟨A,hA⟩ := g.arcs h
  choose B hB using fun j : Bool × Fin (n+1) => g.returns h j.1
    (Nat.le_of_lt_succ j.2.isLt)
  refine ⟨A+univ.sup B,?_⟩
  filter_upwards [hA,hx,eventually_all.mpr hB] with i hi hv hH
  refine ⟨X i,hv,?_,fun z hz => (hi z hz).trans (Nat.le_add_right ..)⟩
  intro b u hu T
  let j : Bool × Fin (n+1) := (b,⟨u,Nat.lt_succ_of_le hu⟩)
  exact (hH j T).trans ((le_sup (f := B) (mem_univ j)).trans (Nat.le_add_left ..))

/-- Uniform in the base size, all projective transformations, and all
initial cuts. The cap may depend on the whole factorization. -/
theorem fusion :
    ∃ B, ∀ᶠ m : ℕ in atTop, ∃ X, p.Fused m B X := by
  by_contra! h
  have ex (i : ℕ) : ∃ m > i, ∀ X, ¬p.Fused m i X := by
    obtain ⟨m,hm,h'⟩ := ((h i).and_eventually (eventually_gt_atTop i)).exists
    exact ⟨m,h',hm⟩
  choose a ha he using ex
  obtain ⟨B,hB⟩ := p.pooled ⟨a,ha⟩
  obtain ⟨i,⟨X,hx⟩,hi⟩ := (hB.and ((eventually_ge_atTop B).filter_mono late)).exists
  exact he i X ⟨hx.volume,fun b u hu T => (hx.self b u hu T).trans hi,
    fun z hz => (hx.arc z hz).trans hi⟩

end Pattern

end Erdos749.Coral
