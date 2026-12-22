import Erdos749.CoralShade

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Orchard Pattern

def Large (m d : ℕ) (X : Finset F) :=
  3 ^ (m*d) ≤ X.card^2 ∧ ∀ x ∈ X, x ≠ 0 ∧ x ∈ cell 3 (m*d)

namespace Pattern

variable (p : Pattern d n)

lemma wide (hm : 0 < m) (X : Finset F) (h : 3^(m*d)-1 ≤ X.card * (3^m)^Fintype.card p.Tip) :
    3^(m*d) ≤ X.card^2 := by
  let k := (3^m)^Fintype.card p.Tip
  have he : 3^(m*d) = k^2 := by
    unfold k
    rw [← pow_mul,← pow_mul, mul_comm (Fintype.card _),← p.tips]
  have hk : 1 < k := one_lt_pow₀ (one_lt_pow₀ (by decide : 1 < 3) hm.ne')
    (by have := p.tips; have := p.pos; omega)
  rw [he] at h ⊢
  change k^2-1 ≤ X.card*k at h
  have : k ≤ X.card := by
    by_contra! h'
    have hh := Nat.mul_le_mul_right k h'
    rw [Nat.succ_mul, ← pow_two] at hh
    omega
  exact Nat.pow_le_pow_left this _

end Pattern

/-- Choose all rows at once, taking a largest level on each half. The
cardinality estimate is exact, with no union bound over target values. -/
theorem spool (p : Pattern d n) (q : Pace) :
    ∃ (g : Rig p q) (X : ℕ → Bool → Finset F),
      (∀ᶠ i in W, ∀ b, Large (q.step i) d (X i b)) ∧
      ∀ b, ∀ x : ℕ → F, (∀ᶠ i in W, x i ∈ X i b) → g.ok b (lift x) := by
  obtain ⟨c,hc,hs⟩ := fill (ι := Slot p.Row d (limit d)) q.rich
  choose v hv using fun a => q.local_value p.pos c a
  have hcell := eventually_all.mpr (fun a =>
    Local.cell (q := q) (d := d) (hv a) (fun x hx => q.value_cell p.pos hs a hx))
  have take (b : Bool) : ∀ᶠ i in W, ∃ z : Finset F × (p.Tip → F),
      Large (q.step i) d z.1 ∧ ∀ x ∈ z.1, ∀ j : p.Tip,
        v (b,j) i (p.snap (q.step i) (j.1.val+1) x) = z.2 j := by
    filter_upwards [hcell] with i hi
    simp only [Nat.mul_one] at hi
    let f (j : p.Tip) (x : F) := v (b,j) i (p.snap (q.step i) (j.1.val+1) x)
    obtain ⟨X,z,hx,he⟩ := shade (q.pos i) p.pos f
      (fun j x h => hi _ _ (p.snap_cell h _))
    exact ⟨(X,z),⟨p.wide (q.pos i) X hx,fun x h => ⟨(he x h).1,(he x h).2.1⟩⟩,
      fun x h => (he x h).2.2⟩
  choose y hy using fun b => choose_event (take b)
  let g : Rig p q := ⟨c,hc,hs,fun a => lift (fun i => (y a.1 i).2 a.2)⟩
  refine ⟨g,fun i b => (y b i).1,eventually_all.mpr (fun b => (hy b).mono
    fun i hi => hi.1),?_⟩
  intro b x hx
  have H := (hy b).and hx
  have hn : lift x ≠ 0 := (lift_ne (y := 0)).mpr
    (H.mono fun i h => (h.1.1.2 _ h.2).1)
  refine ⟨hn,q.fixed.mpr (H.mono fun i h => (h.1.1.2 _ h.2).2),?_⟩
  intro j k
  change q.value p.pos c _ _ = _
  rw [← p.snap_lift q hn, ← hv]
  exact lift_eq.mpr (H.mono fun i h => h.1.2 _ h.2 ⟨j,k⟩)

end Erdos749.Coral
