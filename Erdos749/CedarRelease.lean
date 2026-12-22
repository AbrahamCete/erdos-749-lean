import Erdos749.CedarReset

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Each fresh position costs a single new equation, including
positions at which the two new addresses overlap. -/

namespace Plan

variable (P : Plan c) {σ : P.Kind T S s Y}

lemma fee_eq {j : Gate}
    (h : f (P.stamp T S t x j,i) = f' (P.stamp T S t x j,i)) :
    P.fee T S t x f i j = P.fee T S t x f' i j := by
  rw [fee,fee,h]

lemma dose_same (h : ∀ j ∈ P.gates T S s,
    f (P.stamp T S t x j,i) = f' (P.stamp T S t x j,i)) :
    P.dose T S s g t x f i = P.dose T S s g t x f' i := by
  rw [dose,dose]
  exact congrArg (_+·) (sum_congr rfl fun j hj => P.fee_eq (h j hj))

lemma prescribe (h : Far T S s) (hs : ∀ i ∈ P.alerts σ, P.New σ i)
    (hx : P.Pass T S s g t z x f) (hy : P.Pass T S s g t z x f')
    (he : ∀ i ∉ P.slots σ t x, f i = f' i) : f = f' := by
  funext u
  by_cases hu : u ∈ P.slots σ t x
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨hj,hj',-⟩ := P.pick_ok (hs i hi)
    have hh := (hx _ (P.alert_zone σ hi)).trans (hy _ (P.alert_zone σ hi)).symm
    rw [dose,dose,add_right_inj,← add_sum_erase _ _ hj,← add_sum_erase _ (P.fee T S t x f' i) hj] at hh
    have hg : ∑ j ∈ (P.gates T S s).erase (P.pick σ i), P.fee T S t x f i j =
        ∑ j ∈ (P.gates T S s).erase (P.pick σ i), P.fee T S t x f' i j := by
      exact sum_congr rfl fun j he' => P.fee_eq (he _ fun hw =>
        (mem_erase.mp he').1 (P.slots_hit h hw).2.1)
    rwa [hg,add_left_inj,fee,fee,ite_eq_left hj',ite_eq_left hj'] at hh
  · exact he _ hu

lemma preserve (h : Far T S s) (hs : ∀ i ∈ P.alerts σ, P.New σ i)
    (he : P.record T S s Y t x = σ)
    (hx : f ∈ past (stock B) (P.Pass T S s g t z) (insert x Y)) (hf : f' ∈ stock B)
    (hw : ∀ i ∉ P.slots σ t x, f i = f' i) :
    f' ∈ (past (stock B) (P.Pass T S s g t z) Y).filter (P.Free σ t z x g) := by
  have hh := (in_past.mp hx).2
  apply mem_filter.mpr
  constructor
  · refine in_past.mpr ⟨hf,fun y hy i hi => ?_⟩
    rw [← P.dose_same (f:=f) (fun j _ => hw _ (P.protects h he hs hy j i))]
    exact hh _ (mem_insert_of_mem hy) _ hi
  · intro i hi hn
    have hni : i ∉ P.alerts σ := by
      intro hx'
      exact hn (hs _ hx')
    have he' (j : Gate) (_hj : j ∈ P.gates T S s) :
        f (P.stamp T S t x j,i) = f' (P.stamp T S t x j,i) :=
      hw _ (fun h' => hni (P.slots_hit h h').1)
    rw [← P.dose_same he']
    exact hh _ (mem_insert_self ..) i (mem_union_left _ hi)

theorem release (h : Far T S s) (hT : P.Loaded B T) (hS : P.Loaded B S)
    (hu : P.Input T s X) (hy : Y ⊆ X) (hx : x ∈ X \ Y)
    (he : P.record T S s Y t x = σ) (g : ℕ → ZMod p) (z : Tape p) :
    (past (stock B) (P.Pass T S s g t z) (insert x Y)).card * p^(s+(P.vacant σ).card) ≤
      ((past (stock B) (P.Pass T S s g t z) Y).filter (P.Free σ t z x g)).card := by
  have hs := fun i hi => P.alert_new (i:=i) h hu hy hx he hi
  have hh : (univ : Finset (ZMod p)).card = p := by simp [ZMod.card]
  rw [← P.slots_card h σ t x]
  conv_lhs => rhs; lhs;rw [← hh]
  apply partial_reset (filter_subset _ _) (P.loaded h hT hS hs _ _)
  · exact fun f hf f' hf' => P.prescribe h hs ((in_past.mp hf).2 _ (mem_insert_self ..))
      ((in_past.mp hf').2 _ (mem_insert_self ..))
  · exact fun f hf f' hf' => P.preserve h hs he hf hf'

end Plan

end Erdos749.Cedar
