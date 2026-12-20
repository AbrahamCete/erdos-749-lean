import Erdos749.TrioPlan

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trio

namespace Plan
variable (a : Plan) {k l N : ℕ} {R : a.Matrix} {x y : Link}

def reach (t j : ℕ) :=
  if j < a.lead t + a.tip t then 0
  else if j < a.lead t + 6*a.tip t then 1 else 2

def eye (t j : ℕ) : a.code.Region :=
  if j < a.lead t then univ
  else (Ico (a.burst t) (a.burst t + a.reach t j + 1)).image a.slot

def offset (k l : ℕ) :=
  if a.burst k = a.burst l then a.lead l
  else if a.burst k = a.burst l + 1 then a.lead l + a.tip l
  else a.lead l + 6*a.tip l

lemma sees {j : ℕ} (hj : j < a.upper k l) : a.region k l ⊆ a.eye k j := by
  by_cases h : j < a.lead k
  · rw [eye,ite_eq_left h]; exact subset_univ _
  have he : a.burst k = a.burst l := by
    by_contra he
    rw [upper,ite_eq_right he] at hj
    exact h hj
  rw [eye,ite_eq_right h,Duet.Cycle.region]
  apply image_mono
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  exact mem_Ico.mpr ⟨he.trans_le hl,hu.trans_le (by omega)⟩

lemma tracks {j : ℕ} (hj : j < a.lower k l) :
    a.eye l (a.offset k l + j) = a.region k l := by
  have hh : a.lead l ≤ a.offset k l + j := by unfold offset; split_ifs <;> omega
  rw [eye,ite_eq_right hh.not_gt,Duet.Cycle.region]
  have hr : a.burst l + a.reach l (a.offset k l + j) = a.burst k := by
    unfold reach offset lower at *
    split_ifs at * <;> omega
  rw [hr]

lemma read_back {u : Word} (hu : u ∈ a.kit.full l) :
    a.kit.read l (a.kit.rebase k l u) = a.kit.patch k l (a.kit.read l u) := by
  have he : a.kit.rebase k l u ∈ a.kit.full l :=
    a.kit.lower_sub k l (mem_image_of_mem _ hu)
  have hh := (a.kit.decode hu).1
  have ht : (a.kit.labels l).Nonempty := ⟨_,hh⟩
  have hb : a.kit.base l ∈ a.kit.labels l := by
    rw [Pulse.Kit.base,dite_eq_left ht]; exact ht.choose_spec
  apply a.code.injective l univ (a.kit.decode he).1 _ (a.kit.decode he).2
  exact a.code.valid.mpr fun i => by
    unfold Pulse.Kit.patch
    split_ifs
    · exact a.code.valid.mp hh i
    · exact a.code.valid.mp hb i

def view (t j : ℕ) (u : Word) := a.code.cut (a.eye t j) (a.kit.read t u)

lemma patch_view {u : Word} (hu : u ∈ a.kit.full l) {j : ℕ} (hj : j < a.lower k l) :
    a.view l (a.offset k l + j) (a.kit.rebase k l u) = a.view l (a.offset k l + j) u := by
  rw [view,a.read_back hu,view,a.tracks hj]
  funext i
  change (if i ∈ a.region k l then (if i ∈ a.region k l then _ else _) else _) = _
  by_cases hi : i ∈ a.region k l <;> simp [hi,Relay.Frames.cut]

lemma identity_of_low (hx : x ∈ a.kit.whole k l)
    (hy : y ∈ a.kit.whole k l) (he : a.lens.Match R k l x y)
    (h : ∀ i < l, x.1 i = y.1 i) : x = y := by
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  exact a.lens.match_inj (Shard.raw a.kit hx₁) (Shard.raw a.kit hy₁)
    (Shard.raw a.kit hx₂) (Shard.raw a.kit hy₂) he h

lemma upper_read (hs : a.start ≤ l) (ht : l < k)
    (hx : x ∈ a.kit.pool k l) (hy : y ∈ a.kit.pool k l) (he : a.lens.Match R k l x y)
    {j : ℕ} (hj : j < a.upper k l) (hv : a.view k j x.1 = a.view k j y.1) : x = y := by
  have hx' := a.kit.sub _ _ hx
  have hy' := a.kit.sub _ _ hy
  apply a.identity_of_low hx' hy' he
  intro i hi
  by_cases hh : a.code.lamp i ∈ a.region k l
  · have hm := a.sees hj hh
    have hc := congrFun hv (a.code.lamp i)
    simp only [view,Relay.Frames.cut,hm,↓reduceIte] at hc
    have hw := congrFun (a.kit.decode (mem_product.mp hx').1).2 i
    have hz := congrFun (a.kit.decode (mem_product.mp hy').1).2 i
    rw [← hw,← hz]
    simp only [Relay.Frames.raw,hc]
  · have hc := a.kit.fixed hs ht hx' hy' he.1 hh
    have hw := congrFun (a.kit.decode (mem_product.mp hx').2).2 i
    have hz := congrFun (a.kit.decode (mem_product.mp hy').2).2 i
    have eq := he.1 i hi
    simp only [Relay.Frames.raw,hc] at hw hz
    omega

lemma lower_read (hs : a.start ≤ l) (ht : l < k)
    (hx : x ∈ a.kit.pool k l) (hy : y ∈ a.kit.pool k l) (he : a.lens.Match R k l x y)
    {j : ℕ} (hj : j < a.lower k l)
    (hv : a.view l (a.offset k l+j) x.2 = a.view l (a.offset k l+j) y.2) : x = y := by
  have hx' := a.kit.sub _ _ hx
  have hy' := a.kit.sub _ _ hy
  have hh : a.kit.read l x.2 = a.kit.read l y.2 := by
    funext i
    by_cases hi : i ∈ a.region k l
    · have h := congrFun hv i
      simpa only [view,a.tracks hj,Relay.Frames.cut,hi,↓reduceIte] using h
    · exact a.kit.fixed hs ht hx' hy' he.1 hi
  have eq : x.2 = y.2 := by
    rw [← (a.kit.decode (mem_product.mp hx').2).2,hh,(a.kit.decode (mem_product.mp hy').2).2]
  apply a.identity_of_low hx' hy' he
  exact fun i hi => Nat.add_right_cancel (by simpa only [eq] using he.1 i hi)

end Plan

end Erdos749.Trio
