import Erdos749.ExposureDensity

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

variable {S A B : Bits} {l r j k g : ℕ} {p : ℕ → ℝ} {z : ℝ}

def pairQ (A B : Bits) (x : Pair) := query A x.1 * query B x.2

def valid (S : Bits) (g : ℕ) (x : Pair) :=
  x.1 ⊆ S ∧ x.2 ⊆ S ∧ (x.1 ∩ x.2).card ≤ g

def gone (x : Pair) : ℝ := if (x.1 ∩ x.2).card = 0 then 1 else 0

def Guard (S : Bits) (g : ℕ) (z : ℝ) (v : Draw Pair) :=
  v.On (valid S g) ∧ v.E gone ≤ z

lemma Guard.bind {α : Type} {v : Draw α} {P : α → Prop} {w : α → Draw Pair}
    (ho : v.On P) (h : ∀ F, P F → Guard S g z (w F)) : Guard S g z (v.bind w) :=
  ⟨ho.bind fun x hx => (h x hx).1,
    (ho.mono (f := fun x => (w x).E gone) (g := fun _ => z)
      (fun x hx => (h x hx).2)).trans_eq (v.const _)⟩

def joint (m l r g : ℕ) (z : ℝ) (p : ℕ → ℝ) (x : Pair) :=
  density m l r g z p (x.1 ∩ x.2).card / (C m l * C m r)

lemma Counts.right_small (h : Counts k g S.card l r z p)
    (ha : A ⊆ S) (hb : B ⊆ S) (hc : B.card ≤ k) :
    ∑ F ∈ powersetCard l S, ∑ G ∈ powersetCard r S,
      density S.card l r g z p (F ∩ G).card * (query A F * query B G) =
        C S.card l * C S.card r * (share S.card l A.card * share S.card r B.card) := by
  calc
    _ = ∑ F ∈ powersetCard l S, query A F * (C S.card r * share S.card r B.card) := by
      refine sum_congr rfl fun F hf => ?_
      rw [← h.small hf hb hc,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← Finset.sum_mul,query_sum ha]; ring

lemma Counts.read (h : Counts k g S.card l r z p)
    (ha : A ⊆ S) (hb : B ⊆ S) (hc : A.card+B.card ≤ 2*k+1) :
    (∑ x ∈ powersetCard l S ×ˢ powersetCard r S, joint S.card l r g z p x * pairQ A B x) =
      share S.card l A.card * share S.card r B.card := by
  have hh := h.fits
  have hd := mul_pos (C_pos (show l ≤ S.card by omega)) (C_pos (show r ≤ S.card by omega))
  unfold joint pairQ
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  rw [div_eq_iff hd.ne',mul_comm _ (C S.card l * _),sum_product]
  by_cases hu : B.card ≤ k
  · exact h.right_small ha hb hu
  rw [sum_comm]
  refine Eq.trans ?_ ((h.flip.right_small hb ha (by omega)).trans ?_)
  · refine sum_congr rfl fun G _ => sum_congr rfl fun F _ => ?_
    rw [h.symm,inter_comm,mul_comm (query A F)]
  · ring

lemma Counts.empty (h : Counts k g S.card l r z p) :
    (∑ x ∈ powersetCard l S ×ˢ powersetCard r S, joint S.card l r g z p x * gone x) = z := by
  let t := z * C S.card r / ways S.card l r 0 / (C S.card l * C S.card r)
  calc
    _ = t * ∑ F ∈ powersetCard l S, ∑ G ∈ powersetCard r S,
        if (F ∩ G).card = 0 then (1:ℝ) else 0 := by
      rw [sum_product,Finset.mul_sum]
      refine sum_congr rfl fun F _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun G _ => ?_
      by_cases he : (F ∩ G).card = 0 <;> simp [gone,joint,he,density,t]
    _ = _ := by
      rw [pairs_slice _ _ (Nat.zero_le r)]
      have hh := h.fits
      have hl := C_pos (show l ≤ S.card by omega)
      have hr := C_pos (show r ≤ S.card by omega)
      have hp := h.ways_pos (Nat.zero_le g)
      unfold t
      field_simp

lemma Counts.law (h : Counts k g S.card l r z p) :
    ∃ v : Draw Pair, Guard S g z v ∧ ∀ A ⊆ S, ∀ B ⊆ S, A.card+B.card ≤ 2*k+1 →
      v.E (pairQ A B) = share S.card l A.card * share S.card r B.card := by
  let T := powersetCard l S ×ˢ powersetCard r S
  let w := joint S.card l r g z p
  have hw (x : Pair) (_ : x ∈ T) : 0 ≤ w x := by
    have hh := h.fits
    exact div_nonneg (h.nonneg _) (mul_pos (C_pos (by omega)) (C_pos (by omega))).le
  have hs : ∑ x ∈ T, w x = 1 := by
    simpa [share,fall,pairQ,query] using h.read (empty_subset _) (empty_subset _) (by simp)
  refine ⟨Draw.weighted T w hw hs,⟨?_,h.empty.le⟩,fun _ ha _ hb hc => h.read ha hb hc⟩
  intro f hf
  rw [Draw.weighted_E]
  refine sum_nonneg fun x hx => ?_
  obtain ⟨hl,hr⟩ := mem_product.mp hx
  by_cases he : (x.1 ∩ x.2).card ≤ g
  · exact mul_nonneg (hw x hx) (hf x ⟨(mem_powersetCard.mp hl).1,
      (mem_powersetCard.mp hr).1,he⟩)
  · simp only [w,joint,density,ite_eq_right he,zero_div,zero_mul,le_refl]

end Erdos749.Moment.Exposure
