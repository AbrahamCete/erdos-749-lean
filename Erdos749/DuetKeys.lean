import Erdos749.DuetInk

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

namespace Plan
variable (a : Plan) {p k l N : ℕ} {R : Row p} {x y : Link}

abbrev Key := ℕ × ℕ × a.code.Label
def ink (t : ℕ) (u : Word) (j : ℕ) : a.Key := (t,j,a.view t j u)
def bank (N : ℕ) := (range (N+1)).biUnion fun t =>
  (a.kit.full t).biUnion fun u => (range (a.width*t)).image (a.ink t u)
abbrev Paint (N : ℕ) := Ink.Deck (a.bank N)
abbrev Colours (k : ℕ) := Fin (a.width*k) → Bool
def colour (σ : a.Paint N) (k : ℕ) (u : Word) : a.Colours k :=
  fun i => Ink.bit σ (a.ink k u i)

def key (k l : ℕ) (x : Link) (i : Fin (a.fare k l)) : a.Key :=
  if i.val < a.upper k l then a.ink k x.1 i
  else a.ink l x.2 (a.offset k l + (i.val-a.upper k l))

lemma ink_mem {t j : ℕ} (ht : t ≤ N) {u : Word} (hu : u ∈ a.kit.full t) (hj : j < a.width*t) :
    a.ink t u j ∈ a.bank N :=
  mem_biUnion.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le ht),
    mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩⟩⟩

lemma high {i : ℕ} (hi : i < a.upper k l) : i < a.width*k := by
  unfold Cycle.upper Cycle.lead at hi
  split_ifs at hi <;> omega

lemma low {i : ℕ} (hs : a.start ≤ l) (hi : i < a.lower k l) :
    a.offset k l + i < a.width*l := by
  have := a.quota (a.start_le.trans hs)
  unfold offset Cycle.lower at *
  split_ifs at * <;> omega

lemma left {i : Fin (a.fare k l)} (hi : ¬ i.val < a.upper k l) :
    i.val - a.upper k l < a.lower k l := by
  have h : i.val < a.upper k l + a.lower k l := i.isLt
  omega

lemma member (hN : k ≤ N) (hs : a.start ≤ l) (ht : l < k) (hx : x ∈ a.kit.pool k l)
    (i : Fin (a.fare k l)) : a.key k l x i ∈ a.bank N := by
  obtain ⟨hu,hv⟩ := mem_product.mp (a.kit.sub _ _ hx)
  unfold key
  split_ifs with h
  · exact a.ink_mem hN hu (a.high h)
  · exact a.ink_mem (ht.le.trans hN) hv (a.low hs (a.left h))

lemma unique (hp : 2^a.D ≤ p) (hs : a.start ≤ l) (ht : l < k)
    (hx : x ∈ a.kit.pool k l) (hy : y ∈ a.kit.pool k l) (he : Same R k l x y)
    (i j : Fin (a.fare k l)) (h : a.key k l x i = a.key k l y j) :
    x = y ∧ i = j := by
  unfold key ink at h
  split_ifs at h with hi hj hj
  · simp only [Prod.mk.injEq] at h
    obtain rfl : i = j := Fin.ext h.2.1
    exact ⟨a.upper_read hp hs ht hx hy he hi h.2.2,rfl⟩
  · exact (ht.ne' (congrArg Prod.fst h)).elim
  · exact (ht.ne (congrArg Prod.fst h)).elim
  · simp only [Prod.mk.injEq] at h
    obtain rfl : i = j := Fin.ext (by omega)
    exact ⟨a.lower_read hp hs ht hx hy he (a.left hi) h.2.2,rfl⟩

lemma same_line {σ : a.Paint N} (hs : a.start ≤ l)
    (hx : x ∈ a.kit.whole k l) (hy : y ∈ a.kit.whole k l)
    (hu : a.colour σ k x.1 = a.colour σ k y.1)
    (hv : a.colour σ l x.2 = a.colour σ l y.2) :
    Ink.line σ (a.key k l) (a.kit.replace k l x) =
      Ink.line σ (a.key k l) (a.kit.replace k l y) := by
  funext i
  unfold Ink.line key
  split_ifs with hi
  · exact congrFun hu ⟨i.val,a.high hi⟩
  · have hl := a.left hi
    have hh := congrFun hv ⟨_,a.low hs hl⟩
    simp only [Pulse.Kit.replace,ink,a.patch_view (mem_product.mp hx).2 hl,
      a.patch_view (mem_product.mp hy).2 hl]
    exact hh

end Plan

end Erdos749.Duet
