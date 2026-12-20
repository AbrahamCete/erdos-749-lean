import Erdos749.DuetPlan

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

namespace Plan
variable (a : Plan) {p k l N : ℕ} {R : Row p} {x y : Link}

def eye (t j : ℕ) : a.code.Region :=
  if j < a.lead t then univ
  else if j < a.lead t + a.tip t then {a.slot (a.burst t)}
  else {a.slot (a.burst t),a.slot (a.burst t+1)}

def offset (k l : ℕ) :=
  if a.burst k = a.burst l then a.lead l else a.lead l + a.tip l

lemma sees {j : ℕ} (hj : j < a.upper k l) : a.region k l ⊆ a.eye k j := by
  by_cases h : j < a.lead k
  · rw [eye,ite_eq_left h]; exact subset_univ _
  have he : a.burst k = a.burst l := by
    by_contra he
    rw [Cycle.upper,ite_eq_right he] at hj
    exact h hj
  intro i hi
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hr
  rw [eye,ite_eq_right h,show r = a.burst k by omega]
  split <;> simp

lemma tracks {j : ℕ} (hj : j < a.lower k l) :
    a.eye l (a.offset k l + j) = a.region k l := by
  unfold eye offset Cycle.lower at *
  split_ifs at * <;> try omega
  all_goals
    ext i
    rw [Cycle.region,mem_image]
    simp only [mem_insert,mem_singleton,mem_Ico]
    constructor
    · first
      | rintro (rfl|rfl)
        · exact ⟨a.burst l,⟨le_rfl,by omega⟩,rfl⟩
        · exact ⟨a.burst l+1,⟨by omega,by omega⟩,rfl⟩
      | rintro rfl; exact ⟨a.burst l,⟨le_rfl,by omega⟩,rfl⟩
    · rintro ⟨r,⟨hl,hr⟩,rfl⟩
      first
      | exact congrArg a.slot (by omega)
      | rcases (by omega : r = a.burst l ∨ r = a.burst l+1) with rfl|rfl <;> simp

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

lemma identity_of_low (hp : 2^a.D ≤ p) (hx : x ∈ a.kit.whole k l)
    (hy : y ∈ a.kit.whole k l) (he : Same R k l x y)
    (h : ∀ i < l, x.1 i = y.1 i) : x = y := by
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  exact same_inj hp (a.code.small univ k _ hx₁) (a.code.small univ k _ hy₁)
    (a.code.small univ l _ hx₂) (a.code.small univ l _ hy₂) he h

lemma upper_read (hp : 2^a.D ≤ p) (hs : a.start ≤ l) (ht : l < k)
    (hx : x ∈ a.kit.pool k l) (hy : y ∈ a.kit.pool k l) (he : Same R k l x y)
    {j : ℕ} (hj : j < a.upper k l) (hv : a.view k j x.1 = a.view k j y.1) : x = y := by
  have hx' := a.kit.sub _ _ hx
  have hy' := a.kit.sub _ _ hy
  apply a.identity_of_low hp hx' hy' he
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

lemma lower_read (hp : 2^a.D ≤ p) (hs : a.start ≤ l) (ht : l < k)
    (hx : x ∈ a.kit.pool k l) (hy : y ∈ a.kit.pool k l) (he : Same R k l x y)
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
  apply a.identity_of_low hp hx' hy' he
  exact fun i hi => Nat.add_right_cancel (by simpa only [eq] using he.1 i hi)

end Plan

end Erdos749.Duet
