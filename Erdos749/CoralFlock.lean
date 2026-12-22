import Erdos749.CoralRig

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Pattern

namespace Rig

variable {p : Pattern d n} {q : Pace} (g : Rig p q)

def self (b : Bool) (u : ℕ) (T : S) :=
  {x | g.stratum b u x ∧ g.stratum b u (T/x)}

lemma pairs {b : Bool} {u : ℕ} {T x : S} (h : x ∈ g.self b u T) :
    T ≠ 0 ∧ T ∈ q.field d := by
  have hx := g.main h.1
  have hy := g.main h.2
  rw [← div_mul_cancel₀ T hx.1]
  exact ⟨mul_ne_zero hy.1 hx.1,Subfield.mul_mem _ hy.2 hx.2⟩

lemma one_pair {T : S} : {x : S | x ≠ 0 ∧ x = T/x}.Countable := by
  have he (x : S) (hx : x ≠ 0 ∧ x = T/x) : x^2 = T := by
    rw [pow_two,eq_comm,← div_eq_iff hx.1]
    exact hx.2.symm
  let V := {x : S | x ≠ 0 ∧ x = T/x}
  by_cases hv : V.Nonempty
  · obtain ⟨x,hx⟩ := hv
    refine (({x,-x} : Finset S).finite_toSet.countable).mono ?_
    intro y hy
    simpa only [Finset.mem_coe,mem_insert,mem_singleton] using
      (sq_eq_sq_iff_eq_or_eq_neg.mp ((he y hy).trans (he x hx).symm))
  · change V.Countable; rw [Set.not_nonempty_iff_eq_empty.mp hv]; simp

lemma separate {T : S} (ht : T ≠ 0) (X : Set S) (x : S) :
    {y ∈ X | ¬Disjoint ({x,T/x} : Finset S) ({y,T/y} : Finset S)}.Countable := by
  apply (({x,T/x} : Finset S).finite_toSet.countable).mono
  rintro y ⟨_,h⟩
  obtain ⟨z,hx,hy⟩ := not_disjoint_iff.mp h
  simp only [mem_insert,mem_singleton,Finset.mem_coe] at hx hy ⊢
  rcases hy with rfl | rfl
  · exact hx
  · rcases hx with h|h
    · exact .inr ((div_div_cancel₀ (b := y) ht).symm.trans (congrArg (fun w => T/w) h))
    · exact .inl ((div_div_cancel₀ (b := y) ht).symm.trans
        ((congrArg (fun w => T/w) h).trans (div_div_cancel₀ ht)))

/-- Once a coarser pair is fixed, two evaluations per equation pay exactly
for the new degrees of freedom of one endpoint. -/
theorem flock (b : Bool) (i : Fin n) (T z : S) :
    {x ∈ g.self b (i.val+1) T | q.action (p.part i) x = z ∧ x ≠ T/x}.Countable := by
  let X := {x ∈ g.self b (i.val+1) T | q.action (p.part i) x = z ∧ x ≠ T/x}
  by_cases hx : X.Nonempty
  swap
  · change X.Countable
    rw [Set.not_nonempty_iff_eq_empty.mp hx]; simp
  obtain ⟨x,hx⟩ := hx
  obtain ⟨ht,hT⟩ := g.pairs hx.1
  have hz : z ∈ q.field d := hx.2.1 ▸ q.action_cell (g.main hx.1.1).2 (p.part i)
  let offer (a : p.Row) (x : S) : Finset S :=
    if a.1 = b ∧ a.2.1 = i then {x,T/x} else ∅
  let ctx := q.orbitals d T ∪ q.orbitals d z
  refine q.focus p.pos g.generic g.b X offer (p.price i b) ?_ ?_ ?_ ctx
    (q.orbitals (p.part i).natDegree) ?_ ?_ (N := rounds d) ?_ ?_
  · intro a x hx
    unfold offer price; split
    · exact card_pair hx.2.2
    · rfl
  · rintro ⟨a,j,k⟩ x hx y hy
    simp only [offer] at hy
    split at hy
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      rcases mem_insert.mp hy with rfl|hy
      · exact g.ready hx.1.1 k
      · rw [mem_singleton.mp hy]; exact g.ready hx.1.2 k
    · simp at hy
  · intro a x _
    by_cases h : a.1 = b ∧ a.2.1 = i
    · simpa only [offer,ite_eq_left h] using separate ht X x
    · simp [offer,h]
  · intro x _
    rw [price_sum,← p.span]; exact q.orbital_size ..
  · intro x hx L hL hr
    have H := q.clear_of p.pos hT (L := L) (fun a ha => hL a (mem_union_left _ ha))
    have Z := q.clear_of p.pos hz (L := L) (fun a ha => hL a (mem_union_right _ ha))
    have xx := q.resume (p.law i) (g.main hx.1.1).1 (hx.2.1.symm ▸ Z) hr
    refine ⟨xx.mem, ?_⟩
    intro a y hy
    unfold offer at hy
    split at hy
    · rcases mem_insert.mp hy with rfl|hy
      · exact xx.seen
      · rw [mem_singleton.mp hy]; exact (H.div xx).seen
    · simp at hy
  · have hh : ctx.card ≤ d+d := (card_union_le ..).trans
      (Nat.add_le_add (q.orbital_size ..) (q.orbital_size ..))
    rw [p.rows]; unfold rounds; omega
  · intro a
    unfold price limit; split <;> simp [mul_comm]

end Rig

end Erdos749.Coral
