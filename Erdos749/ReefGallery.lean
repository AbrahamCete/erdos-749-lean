import Erdos749.ReefScene

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {g : Pattern d n} {q : Pace}

def Tags (m : ℕ) (_g : Pattern d n) (t : Bool → Fin n → F) :=
  ∀ b j, t b j ≠ 0 ∧ t b j ∈ cell 3 (m*d)

def Case (m : ℕ) (v : Bool → Ports g) (X : Bool → Finset F)
    (t : Bool → Fin n → F) (z : Arc) :=
  contacts (scene m (v false) (X false) (t false)) (scene m (v true) (X true) (t true)) z

lemma veil (a₀ : Rig g q) {X : ℕ → Bool → Finset F}
    (h : a₀.Lifted X) (hd : n ≤ d) (v : Bool → Ports g) :
    ∃ B, ∀ᶠ i in Coral.W, ∀ z : (Bool → Fin n → F) × Arc,
      Tags (q.step i) g z.1 ∧ z.2.valid (q.step i * d) →
      (Case (q.step i) v (X i) z.1 z.2).card ≤ B := by
  refine collect (α := (Bool → Fin n → F) × Arc) (fun i z => Tags (q.step i) g z.1 ∧ z.2.valid (q.step i * d))
    (fun i z => Case (q.step i) v (X i) z.1 z.2)
    (fun i => ⟨(skybox (q.step i*d)).card, fun _ =>
      (card_filter_le ..).trans (card_filter_le ..)⟩) ?_
  intro y hy
  let z i := (y i).2
  have hz : ∀ᶠ i in Coral.W, (z i).valid (q.step i*d) := hy.mono fun _ h => h.2
  let t (b : Bool) (j : Fin n) (i : ℕ) := (y i).1 b j
  have ht (b j) : lift (t b j) ≠ 0 ∧ lift (t b j) ∈ q.field d := by
    exact ⟨(lift_ne (y := 0)).mpr (hy.mono fun _ hi => (hi.1 b j).1),
      q.fixed.mpr (hy.mono fun _ hi => (hi.1 b j).2)⟩
  let a i := (z i).a
  let b i := (z i).b
  let c i := (z i).c
  let e i := (z i).e
  have hn : lift a * lift e ≠ lift b * lift c := by
    rw [← map_mul,← map_mul]
    exact lift_ne.mpr (hz.mono fun _ hi => hi.2.2.2.2)
  have hc := transverse a₀ hd v _ ht (q.fixed.mpr (hz.mono fun _ hi => hi.1))
    (q.fixed.mpr (hz.mono fun _ hi => hi.2.1))
    (q.fixed.mpr (hz.mono fun _ hi => hi.2.2.1))
    (q.fixed.mpr (hz.mono fun _ hi => hi.2.2.2.1)) hn
  refine ⟨_,hc,?_⟩
  intro x hx
  refine ⟨?_,project a₀ (b := false) (v := v false) (t := fun i => (y i).1 false) h (hx.mono fun _ hi => (mem_filter.mp hi).1),?_⟩
  · rw [← map_mul,← map_add]
    exact (lift_ne (y := 0)).mpr (hx.mono fun _ hi => (mem_filter.mp hi).2.1)
  · unfold frac
    rw [← map_mul,← map_mul,← map_add,← map_add]
    have he : lift (a*x+b) / lift (c*x+e) = lift ((a*x+b)/(c*x+e)) := (Germ.coe_div ..).symm
    rw [he]
    exact project a₀ (b := true) (v := v true) (t := fun i => (y i).1 true) h (hx.mono fun _ hi => (mem_filter.mp hi).2.2)

structure Gallery (m B : ℕ) (book : Finset (Bool → Ports g)) (X : Bool → Finset F)
    : Prop extends g.Fused m B X where
  shows : ∀ v ∈ book, ∀ t, Tags m g t → ∀ z : Arc, z.valid (m*d) →
    (Case m v X t z).card ≤ B

theorem pooled (hd : n ≤ d) (book : Finset (Bool → Ports g)) (q : Pace) :
    ∃ B, ∀ᶠ i in Coral.W, ∃ X, Gallery (q.step i) B book X := by
  obtain ⟨a₀,X,hx,h⟩ := spool g q
  obtain ⟨A,hA⟩ := a₀.arcs h
  choose B hB using fun j : Bool × Fin (n+1) => a₀.returns h j.1
    (Nat.le_of_lt_succ j.2.isLt)
  choose E hE using fun v : ↥book => veil a₀ h hd v.val
  refine ⟨A+univ.sup B+univ.sup E,?_⟩
  filter_upwards [hA,hx,eventually_all.mpr hB,eventually_all.mpr hE] with i hi hv hH hg
  refine ⟨X i,⟨⟨hv,?_,fun z hz => (hi z hz).trans (by omega)⟩,?_⟩⟩
  · intro b u hu T
    let j : Bool × Fin (n+1) := (b,⟨u,Nat.lt_succ_of_le hu⟩)
    exact (hH j T).trans ((le_sup (f := B) (mem_univ j)).trans (by omega))
  · intro v h t ht z hz
    let y : ↥book := ⟨v,h⟩
    exact (hg y (t,z) ⟨ht,hz⟩).trans
      ((le_sup (f := E) (mem_univ y)).trans (Nat.le_add_left ..))

/-- The same level sets work at every unshifted cut and for every
simultaneous wiring of the finitely many requested pairs of ports. -/
theorem gallery (hd : n ≤ d) (book : Finset (Bool → Ports g)) :
    ∃ B, ∀ᶠ m : ℕ in atTop, ∃ X, Gallery m B book X := by
  by_contra! h
  have ex (i : ℕ) : ∃ m > i, ∀ X, ¬Gallery m i book X := by
    obtain ⟨m,hm,h'⟩ := ((h i).and_eventually (eventually_gt_atTop i)).exists
    exact ⟨m,h',hm⟩
  choose a ha he using ex
  obtain ⟨B,hB⟩ := pooled hd book ⟨a,ha⟩
  obtain ⟨i,⟨X,hx⟩,hi⟩ := (hB.and ((eventually_ge_atTop B).filter_mono late)).exists
  exact he i X ⟨⟨hx.volume,fun b u hu T => (hx.self b u hu T).trans hi,
    fun z hz => (hx.arc z hz).trans hi⟩,fun v hv t ht z hz =>
    (hx.shows v hv t ht z hz).trans hi⟩

end Erdos749.Reef
