import Erdos749.ReefChannel

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {g : Pattern d n} {q : Pace} (a₀ : Rig g q)

/-- Projective elimination reads either word from the other. -/
theorem transverse (hd : n ≤ d) (V : Bool → Ports g) (t : Bool → Fin n → S)
    (ht : ∀ b i, t b i ≠ 0 ∧ t b i ∈ q.field d)
    {a b c e : S} (ha : a ∈ q.field d) (hb : b ∈ q.field d)
    (hc : c ∈ q.field d) (he : e ∈ q.field d) (h : a*e ≠ b*c) :
    {x | c*x+e ≠ 0 ∧ Channel a₀ false (V false) (t false) x ∧
      Channel a₀ true (V true) (t true) (frac a b c e x)}.Countable := by
  let f (z : Bool) (x : S) := if z then frac a b c e x else x
  let ctx := (q.orbitals d a ∪ q.orbitals d b) ∪ (q.orbitals d c ∪ q.orbitals d e)
  have hc' : ctx.card ≤ 4*d := by
    rw [show 4*d = d+d+(d+d) by omega]
    exact (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add (q.orbital_size ..) (q.orbital_size ..)))
      ((card_union_le ..).trans (Nat.add_le_add (q.orbital_size ..) (q.orbital_size ..))))
  refine incidence a₀ hd _ f ⟨ctx,hc',?_⟩ V t ht ?_
  · intro x hx z L hL hF
    have A := q.clear_of g.pos ha (L := L) fun y hy =>
      hL y (mem_union_left _ (mem_union_left _ hy))
    have B := q.clear_of g.pos hb (L := L) fun y hy =>
      hL y (mem_union_left _ (mem_union_right _ hy))
    have C := q.clear_of g.pos hc (L := L) fun y hy =>
      hL y (mem_union_right _ (mem_union_left _ hy))
    have E := q.clear_of g.pos he (L := L) fun y hy =>
      hL y (mem_union_right _ (mem_union_right _ hy))
    have X : q.clear L x := by
      cases z
      · exact hF
      · have ht := (B.sub (E.mul hF)).div ((C.mul hF).sub A)
        change q.clear L ((b - e * frac a b c e x)/(c * frac a b c e x - a)) at ht
        rwa [reverse h hx.1] at ht
    refine ⟨X.mem, ?_⟩
    rintro (_|_)
    · exact X
    · exact ((A.mul X).add B).div ((C.mul X).add E)
  · intro x hx z
    cases z
    · exact hx.2.1
    · exact hx.2.2

def skybox (d : ℕ) : Finset F :=
  if hd : 0 < d then (circle hd).choose else ∅

lemma skybox_mem (hd : 0 < d) {x : F} :
    x ∈ skybox d ↔ x ≠ 0 ∧ x ∈ cell 3 d := by
  rw [skybox,dite_eq_left hd]; exact (circle hd).choose_spec.2 x

def level (m : ℕ) (g : Pattern d n) (i : Fin n) (X : Finset F) (z x : F) :=
  x ≠ 0 ∧ x ^ (g.part i).eval ((3:ℤ)^m) = 1 ∧
  z*x ∈ X.image (g.snap m (i.val+1))

def sweep (m : ℕ) (v : Ports g) (x : Fin n → F) :=
  ∏ i ∈ v.mask, x i ^ (v.mult i).eval ((3:ℤ)^m)

def scene (m : ℕ) (v : Ports g) (X : Finset F) (t : Fin n → F) :=
  (skybox (m*d)).filter (fun a =>
    ∃ x : Fin n → F, sweep m v x = a ∧ ∀ i ∈ v.mask, level m g i X (t i) (x i))

lemma project {v : Ports g} {b : Bool} {X : ℕ → Bool → Finset F}
    (h : a₀.Lifted X) {t : ℕ → Fin n → F} {y : ℕ → F}
    (hy : ∀ᶠ i in Coral.W, y i ∈ scene (q.step i) v (X i b) (t i)) :
    Channel a₀ b v (fun j => lift fun i => t i j) (lift y) := by
  obtain ⟨x,hx⟩ := choose_event
    (P := fun i x => sweep (q.step i) v x = y i ∧
      ∀ j ∈ v.mask, level (q.step i) g j (X i b) (t i j) (x j))
    (hy.mono fun _ hi => (mem_filter.mp hi).2)
  let f j := lift fun i => x i j
  have hn (j) (hj : j ∈ v.mask) : f j ≠ 0 :=
    (lift_ne (y := 0)).mpr (hx.mono fun _ hi => (hi.2 j hj).1)
  refine ⟨f,?_,?_⟩
  · have hh := lift_eq.mpr (hx.mono fun i hi => hi.1)
    rw [← hh]
    let alg (j : Fin n) (i : ℕ) := x i j ^ (v.mult j).eval ((3:ℤ)^q.step i)
    unfold PortWord
    refine (prod_congr rfl fun j hj => q.action_lift (hn j hj) (v.mult j)).trans ?_
    change (∏ j ∈ v.mask, lift (alg j)) = _
    rw [← map_prod]
    apply lift_eq.mpr
    filter_upwards with i
    rw [Finset.prod_apply]; rfl
  · intro j hj
    refine ⟨⟨hn j hj,?_⟩,?_⟩
    · rw [q.action_lift (hn j hj)]
      exact (lift_eq (y := 1)).mpr (hx.mono fun _ hi => (hi.2 j hj).2.1)
    · unfold f
      rw [← map_mul]
      exact a₀.projection h b _ (hx.mono fun _ hi => (hi.2 j hj).2.2)

end Erdos749.Reef
