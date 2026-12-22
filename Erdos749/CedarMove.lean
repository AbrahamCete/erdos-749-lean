import Erdos749.CedarCost

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! An unchanged label costs two orientations. The only other local
transition repartitions k ground units, charged in dimension k. -/

variable {A B : Tape p → Tape p}

def Charge (L : ℕ) (A B : Tape p → Tape p) (a n i : ℕ) :=
  ∃ Z : Finset (Sky p), Z.card ≤ box L ∧ ∀ α β : ZMod p, α ≠ 0 → α+β ≠ 0 →
    slope α β ∉ Z → Price A B α β a n i

lemma common (h : Marks A a U) (h' : Marks B a V)
    (hu : Over q U) (hv : Over q V) (he : width U = k*q.size)
    (he' : width V = k*q.size) (hk : k ≤ L) :
    Charge L A B a (k*q.size) L := by
  obtain ⟨F,hF⟩ := h.sheet hu
  obtain ⟨G,hG⟩ := h'.sheet hv
  rw [he] at hF
  rw [he'] at hG
  let l := Leaf.mk a (k*q.size)
  have hj : Joint q l l A B F G := ⟨⟨rfl,le_rfl⟩,hF,hG⟩
  have hc : F.card ≤ L := (Nat.le_of_mul_le_mul_right hF.count q.pos).trans hk
  obtain ⟨Z,hZ,hz⟩ := hj.uniform hc
  refine ⟨Z,hZ,?_⟩
  intro α β ha _ hs t W hw
  refine (hz α β ha hs t W ?_ ?_).trans (Nat.pow_le_pow_right (by decide) hc)
  · intro x _ i hi hh;omega
  · intro f hf
    exact .inr fun x hx y hy => hF.localize f hf _ _ (hw _ hx _ hy)

lemma Charge.enclose {Y Z : Bars}
    (h : Marks A a (Y++U++Z)) (h' : Marks B a (Y++V++Z))
    (hu : Over q U) (hv : Over q V) (he : width U = k*q.size)
    (he' : width V = k*q.size) (hk : k ≤ L) :
    Charge L A B a (width (Y++V++Z)) ((Y++V++Z).length+L) := by
  rw [marks_append,marks_append] at h h'
  obtain ⟨X,hX,hx⟩ := common h.1.2 h'.1.2 hu hv he he' hk
  refine ⟨X,hX,fun α β ha hb hs => ?_⟩
  have hl := h.1.1.price h'.1.1 hb
  have hm := hx α β ha hb hs
  have hz := h'.2
  rw [width_append,he'] at hz
  have hz' := h.2
  rw [width_append,he] at hz'
  have hr := hz'.price hz hb
  rw [width_append,width_append,he',List.length_append,List.length_append]
  exact ((hl.add hm).add hr).up (by omega)

lemma scale_over (q : Rod) (X : Bars) : Over q (scale X q) := by
  intro u hu
  obtain ⟨v,-,rfl⟩ := List.mem_map.mp hu
  exact ⟨v,rfl⟩

theorem Move.charge (hm : Move L U V) (h : Marks A a U) (h' : Marks B a V) :
    Charge L A B a (Cedar.width V) (V.length+L) := by
  rcases hm with rfl|⟨Y,Z,X,X',q,hh,hk,rfl,rfl⟩
  · exact ⟨∅,by simp,fun _ _ _ hb _ => (h.price h' hb).up (Nat.le_add_right ..)⟩
  · exact Charge.enclose h h' (scale_over q X) (scale_over q X')
      (scale_width ..) (by rw [scale_width,hh]) hk

namespace Plan

variable (P : Plan c)

def invoice (T S : Shell c) (l : Leaf) := (P.plot S l).length + if P.Event T S l then P.L else 0
def bill (T S : Shell c) (l : Leaf) := 2^(P.invoice T S l)
def prefixCap := 2^(P.leaves + P.L)

lemma total (T S : Shell c) (a : ℕ) :
    ∏ l ∈ S.before a, P.bill T S l ≤ P.prefixCap := by
  unfold bill invoice prefixCap
  rw [prod_pow_eq_pow_sum,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hs : S.before a ⊆ S.leaves := filter_subset _ _
  have hh : ((S.before a).filter (P.Event T S)).card ≤ 1 :=
    card_le_one.mpr (fun _ hl _ hu => P.event_unique (mem_filter.mp hl).2 (mem_filter.mp hu).2)
  exact Nat.add_le_add ((sum_le_sum_of_subset hs).trans (P.census S))
    ((Nat.mul_le_mul_right _ hh).trans_eq (one_mul _))

def Pricing (T S : Shell c) (a : ℕ) (α β : ZMod p) :=
  ∀ l ∈ S.before a, Price (P.raw T) (P.raw S) α β l.a l.b (P.invoice T S l)

theorem charges (h : Bridge P T S d a) (p : ℕ) [Fact p.Prime] :
    ∃ Z : Finset (Sky p), Z.card ≤ c.leaves*box P.L ∧ ∀ α β : ZMod p, α ≠ 0 →
      α+β ≠ 0 → slope α β ∉ Z → P.Pricing T S a α β := by
  have he (l) (hl : l ∈ S.before a) : Charge P.L (P.raw T (p:=p)) (P.raw S)
      l.a l.b (P.invoice T S l) := by
    obtain ⟨U,hu,hv,ht⟩ := h.compare hl
    have hu' := P.origin (p:=p) hu
    have hv' := P.raw_marks (p:=p) (before_iff.mp hl).1
    unfold invoice
    rw [← P.plot_width (before_iff.mp hl).1]
    split
    · exact hv.charge hu' hv'
    · rename_i hn
      rw [ht.resolve_right hn] at hu'
      exact ⟨∅,by simp,fun _ _ _ hb _ => (hu'.price hv' hb).up (Nat.le_add_right ..)⟩
  unfold Charge at he
  choose! Z hZ hz using he
  refine ⟨(S.before a).biUnion Z,?_,?_⟩
  · exact (card_biUnion_le_card_mul _ _ _ hZ).trans (Nat.mul_le_mul_right _
      ((card_le_card (show S.before a ⊆ S.leaves from filter_subset _ _)).trans S.census))
  · intro α β ha hb hs l hl
    exact hz l hl α β ha hb (fun he' => hs (mem_biUnion.mpr ⟨l,hl,he'⟩))

end Plan

end Erdos749.Cedar
