import Erdos749.CedarChoice

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Merge conditional counting with the factorial moment estimate.
The p^k costs for freezing and for releasing k coordinates cancel. -/

namespace Plan

variable (P : Plan c) {σ : P.Kind T S s Y}

theorem class_sum (h : Far T S s) (hc : P.Valid g)
    (hT : P.Loaded B T) (hS : P.Loaded B S) (hu : P.Input T s X)
    (hy : Y ⊆ X) (hw : W ⊆ X \ Y)
    (he : ∀ x ∈ W, P.record T S s Y t x = σ) (z : Tape p) :
    (∑ x ∈ W, (past (stock B) (P.Pass T S s g t z) (insert x Y)).card) * p^(s/2) ≤
      (past (stock B) (P.Pass T S s g t z) Y).card * 2^c.limit := by
  let k := (P.vacant σ).card
  let V := past (stock B) (P.Pass T S s g t z) Y
  have hh (f : Table p) (_hf : f ∈ V) :
      (W.filter (fun x => P.Free σ t z x g f)).card ≤ p^k * (2^c.limit * p^(s-s/2)) :=
    P.choice h hc hu ((filter_subset _ _).trans (hw.trans sdiff_subset))
      (fun x hx => he _ (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2)
  have he' := sum_le_sum (s:=W) (fun x hx => P.release h hT hS hu hy (hw hx) (he x hx) g z)
  rw [← sum_mul] at he'
  have ht := he'.trans (transpose W V (fun x f => P.Free σ t z x g f) hh)
  have eq : p^(s+k) = p^(s/2) * (p^(s-s/2) * p^k) := by
    rw [← pow_add,← pow_add,show s/2+(s-s/2+k) = s+k by omega]
  have hp := (Fact.out : p.Prime).pos
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p^(s-s/2)*p^k by positivity)
  rw [mul_assoc,← eq]
  exact ht.trans_eq (by unfold k V;ac_rfl)

def tax (c : Config) (m : ℕ) := (m+1)^(2*(c.D+3)) * 2^c.limit

lemma one_more (h : Far T S s) (hc : P.Valid g)
    (hT : P.Loaded B T) (hS : P.Loaded B S) (hu : P.Input T s X)
    (hy : Y ⊆ X) (hm : Y.card < m) (t z : Tape p) :
    (∑ x ∈ X \ Y, (past (stock B) (P.Pass T S s g t z) (insert x Y)).card) * p^(s/2) ≤
      (past (stock B) (P.Pass T S s g t z) Y).card * tax c m := by
  let F (x : Tape p) := (past (stock B) (P.Pass T S s g t z) (insert x Y)).card
  let A := (past (stock B) (P.Pass T S s g t z) Y).card
  have hi : ∀ x ∈ X \ Y, P.record T S s Y t x ∈ (univ : Finset (P.Kind T S s Y)) :=
    fun _ _ => mem_univ _
  have hh (r : P.Kind T S s Y) (_ : r ∈ univ) :
      (∑ x ∈ X \ Y with P.record T S s Y t x = r, F x) * p^(s/2) ≤ A * 2^c.limit :=
    P.class_sum h hc hT hS hu hy (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2) z
  change (∑ x ∈ X \ Y, F x) * _ ≤ A * _
  rw [← sum_fiberwise_of_maps_to hi F,sum_mul]
  have hb := sum_le_card_nsmul _ _ _ hh
  rw [smul_eq_mul,card_univ] at hb
  apply hb.trans
  rw [tax,mul_left_comm A]
  exact Nat.mul_le_mul_right _ (P.patterns T S s Y hm)

theorem moment (h : Far T S s) (hc : P.Valid g)
    (hT : P.Loaded B T) (hS : P.Loaded B S) (hu : P.Input T s X)
    (t z : Tape p) (m : ℕ) :
    (heavy X (stock B) (P.Pass T S s g t z) m).card * (p^(s/2))^m ≤
      (stock B).card * (tax c m)^m :=
  heavy_bound fun _ hy hm => P.one_more h hc hT hS hu hy hm t z

end Plan

end Erdos749.Cedar
