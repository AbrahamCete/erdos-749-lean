import Erdos749.RelayEncoding

open Finset Real AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Plan
variable (a : Plan) {p k l L : ℕ} {R : Row p} {τ : Maps} {x y : a.Pairing}

def column (x : a.Pairing) (i : Fin a.m) := (x.1 i,x.2 i)

lemma ink_in (hf : a.Fits R L k (τ k)) (hg : a.Fits R L l (τ l))
    (hx : x ∈ a.deck R L τ k l) : a.ink τ k l x ∈ a.pool univ k l := by
  obtain ⟨hu,hv⟩ := mem_product.mp hx
  exact mem_product.mpr ⟨a.packed_in hf hu,a.packed_in hg hv⟩

lemma lock_column (hl : l ≤ k) (hf : a.Fits R L k (τ k)) (hg : a.Fits R L l (τ l))
    (hx : x ∈ a.deck R L τ k l) (hy : y ∈ a.deck R L τ k l)
    (he : Same R k l (a.ink τ k l x) (a.ink τ k l y)) {i : Fin a.m}
    (hi : a.cycles k i ≤ a.load l i) :
    a.column y i = a.column x i ∨ a.column y i = (a.column x i).swap := by
  have ha := a.head_align hl (a.ink_in hf hg hy) (a.ink_in hf hg hx) he.symm.1
  simp only [heads,ink,packed_lead] at ha
  obtain ⟨hu,hv⟩ := mem_product.mp hx
  obtain ⟨hw,hz⟩ := mem_product.mp hy
  exact a.core.lock hi (mem_sdiff.mp hw).1 (mem_sdiff.mp hz).1 (mem_sdiff.mp hu).1
    (mem_sdiff.mp hv).1 (a.core.split_align hl (mem_sdiff.mp hw).1 (mem_sdiff.mp hz).1
      (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 ha (mem_univ i)) (mem_univ i)

lemma rigid (hl : l < k) (hf : a.Fits R L k (τ k)) (hg : a.Fits R L l (τ l))
    (hx : x ∈ a.deck R L τ k l) (hy : y ∈ a.deck R L τ k l)
    (he : Same R k l (a.ink τ k l x) (a.ink τ k l y)) {i : Fin a.m}
    (hi : a.cycles k i ≤ a.load l i) : a.column y i = a.column x i := by
  rcases a.lock_column hl.le hf hg hx hy he hi with h|h
  · exact h
  have hv := a.core.valid.mp (mem_sdiff.mp (mem_product.mp hx).2).1 i
  have hw := a.core.valid.mp (mem_sdiff.mp (mem_product.mp hy).1).1 i
  simp only [Frames.cell,mem_univ,↓reduceIte] at hv hw
  have hs : y.1 i = x.2 i := congrArg Prod.fst h
  rw [hs] at hw
  exact (hl.ne (a.core.unique_time hv hw)).elim

lemma by_column (h : ∀ i, a.column y i = a.column x i) : y = x :=
  Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => congrArg Prod.snd (h i))

lemma column_inj : Function.Injective a.column := fun _ _ he => a.by_column (congrFun he)

lemma diagonal (hf : a.Fits R L k (τ k)) (hx : x ∈ a.deck R L τ k k) :
    (a.agreement R L τ k k x).card ≤ 2^a.m := by
  let T (i : Fin a.m) : Finset (ℕ × ℕ) := {a.column x i,(a.column x i).swap}
  apply le_trans (b := (Fintype.piFinset T).card)
  · apply card_le_card_of_injOn a.column _ a.column_inj.injOn
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    apply Fintype.mem_piFinset.mpr
    intro i
    simpa only [T,mem_insert,mem_singleton] using
      a.lock_column le_rfl hf hf hx hy he (a.core.precision (i := i) k)
  · rw [Fintype.card_piFinset]
    have ht (i : Fin a.m) : (T i).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    simpa using prod_le_prod (s := univ) (fun i _ => ht i)

lemma complete (hl : l < k) (h : a.time k ≤ l) (hf : a.Fits R L k (τ k))
    (hg : a.Fits R L l (τ l)) (hx : x ∈ a.deck R L τ k l) :
    (a.agreement R L τ k l x).card ≤ 1 := by
  have hs : a.agreement R L τ k l x ⊆ {x} := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_singleton.mpr (a.by_column fun i => a.rigid hl hf hg hx hy he (a.mono h i))
  exact (card_le_card hs).trans (card_singleton _).le

lemma rest_equal (hl : l < k) (hf : a.Fits R L k (τ k)) (hg : a.Fits R L l (τ l))
    (hx : x ∈ a.deck R L τ k l) (hy : y ∈ a.deck R L τ k l)
    (he : Same R k l (a.ink τ k l x) (a.ink τ k l y)) :
    a.core.cut (a.region k l)ᶜ x.1 = a.core.cut (a.region k l)ᶜ y.1 ∧
    a.core.cut (a.region k l)ᶜ x.2 = a.core.cut (a.region k l)ᶜ y.2 := by
  have ht (i : Fin a.m) (hi : i ∉ a.region k l) : a.column y i = a.column x i := by
    have hr := a.frozen_out hl.le hi
    exact a.rigid hl hf hg hx hy he (hr.symm.le.trans (a.core.precision l))
  constructor
  · funext i; by_cases hi : i ∈ a.region k l
    · simp [Frames.cut,hi]
    simpa [Frames.cut,hi,column] using (congrArg Prod.fst (ht i hi)).symm
  · funext i; by_cases hi : i ∈ a.region k l
    · simp [Frames.cut,hi]
    simpa [Frames.cut,hi,column] using (congrArg Prod.snd (ht i hi)).symm

end Plan

end Erdos749.Relay
