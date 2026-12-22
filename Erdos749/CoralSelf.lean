import Erdos749.CoralFlock

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

namespace Pace

lemma action_div (q : Pace) (P : Polynomial ℤ) (x y : S) :
    q.action P (x/y) = q.action P x / q.action P y := by
  simp only [action,map_div₀,div_zpow,Finset.prod_div_distrib]

end Pace

namespace Rig

variable {p : Pattern d n} {q : Pace} (g : Rig p q)

/-- Uniform scarcity on all projected levels, proved from the lowest upwards. -/
theorem self_small (b : Bool) {u : ℕ} (hu : u ≤ n) (T : S) :
    (g.self b u T).Countable := by
  induction u generalizing T with
  | zero =>
    apply (Set.countable_singleton (1 : S)).mono
    intro x h
    obtain ⟨y,hy,rfl⟩ := h.1
    exact p.view_zero q hy.1 hy.2.1
  | succ k ih =>
    let i : Fin n := ⟨k,hu⟩
    have hs := ih (by omega) (q.action (p.part i) T)
    have hc := hs.biUnion (t := fun z _ =>
      {x ∈ g.self b (i.val+1) T | q.action (p.part i) x = z ∧ x ≠ T/x})
      (fun z _ => g.flock b i T z)
    apply ((one_pair (T := T)).union hc).mono
    intro x h
    by_cases he : x = T/x
    · exact .inl ⟨(g.main h.1).1, he⟩
    · have h' : q.action (p.part i) x ∈ g.self b i (q.action (p.part i) T) := by
        refine ⟨g.lower h.1, ?_⟩
        rw [← q.action_div]
        exact g.lower h.2
      exact .inr (Set.mem_iUnion₂.mpr ⟨_,h',h,rfl,he⟩)

end Rig

namespace Pattern
variable {p : Pattern d n} {q : Pace}

/-- Freeze an initial segment, then every finer projection has countable fibres. -/
structure Cut (p : Pattern d n) (q : Pace) (f : S → S) (X : Set S) where
  l : ℕ
  bound : l ≤ n
  tag : S
  tag_mem : tag ∈ q.field d
  fixed : ∀ x ∈ X, p.view q l (f x) = tag
  thin : ∀ i : Fin n, l ≤ i.val → ∀ t, {x ∈ X | p.view q (i.val+1) (f x) = t}.Countable

lemma Cut.shrink {f : S → S} {X Y : Set S} (a : Cut p q f X) (h : Y ⊆ X) :
    Nonempty (Cut p q f Y) :=
  ⟨⟨a.l,a.bound,a.tag,a.tag_mem,fun x hx => a.fixed x (h hx),fun i hi t =>
    by apply (a.thin i hi t).mono; intro x hx; exact ⟨h hx.1,hx.2⟩⟩⟩

theorem restrict (p : Pattern d n) (q : Pace) (f : S → S) {X : Set S}
    (hx : ¬ X.Countable) (hm : ∀ x ∈ X, f x ≠ 0 ∧ f x ∈ q.field d) :
    ∃ Y ⊆ X, ¬Y.Countable ∧ Nonempty (Cut p q f Y) := by
  let good (i : ℕ) := ∃ Y ⊆ X, ¬ Y.Countable ∧ ∃ t ∈ q.field d,
    ∀ x ∈ Y, p.view q i (f x) = t
  have he : good 0 := ⟨X,subset_rfl,hx,1,Subfield.one_mem _,
    fun x ha => p.view_zero q (hm x ha).1 (hm x ha).2⟩
  let U := (range (n+1)).filter good
  have hU : U.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩⟩
  let l := U.max' hU
  obtain ⟨hl,Y,hy,hc,t,ht,hf⟩ := mem_filter.mp (U.max'_mem hU)
  refine ⟨Y,hy,hc,⟨⟨l,Nat.le_of_lt_succ (mem_range.mp hl),t,ht,hf,?_⟩⟩⟩
  intro i hi z
  by_contra hb
  obtain ⟨x,hx'⟩ := Set.nonempty_iff_ne_empty.mpr
    (show {x ∈ Y | p.view q (i.val+1) (f x) = z} ≠ ∅ from
      fun h => hb (by rw [h]; simp))
  have hz : z ∈ q.field d := hx'.2 ▸ q.action_cell (hm x (hy hx'.1)).2 (p.back (i.val+1))
  have hh : i.val + 1 ∈ U := mem_filter.mpr ⟨mem_range.mpr (by omega),
    _,(fun _ hx => hy hx.1),hb,z,hz,(fun _ hx => hx.2)⟩
  exact Nat.not_succ_le_self _ ((U.le_max' _ hh).trans hi)

end Pattern

end Erdos749.Coral
