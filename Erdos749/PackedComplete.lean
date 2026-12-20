import Erdos749.PackedTest

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Packed

open Erdos749.Packets Erdos749.FiniteTest

/-- All sums are capped, including the tail. No gaps through N−1. -/
def CompletePrefix (C N : ℕ) :=
  ∃ F ⊆ range N, (∀ n, sumRep ↑F n ≤ C) ∧ ∀ n < N, 0 < sumRep ↑F n

lemma certify_all {N C s : ℕ} {xs : List ℕ}
    (hs : s ≤ 4095) (hx : shape anyPoint xs s N = true)
    (hc : capped (2*N) N C xs) (hl : covered N xs []) :
    CompletePrefix C N := by
  obtain ⟨hd,hF,hcard⟩ := ordered hx
  have hh := hcard.trans_le hs
  have hw (n : ℕ) := (@signals xs.toFinset ↑xs.toFinset n (fun _ _ => Iff.rfl)).1
  refine ⟨_,hF,?_,?_⟩
  · intro n
    rw [← hw]
    by_cases hn : n < 2*N
    · exact upper hd hF hh le_rfl hc hn
    · by_contra! h
      obtain ⟨t,ht⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
      obtain ⟨⟨hl,hr⟩,he⟩ := mem_solutions.mp ht
      exact hn (mem_range.mp (support_range hF (mem_support.mpr ⟨_,hl,_,hr,he⟩)))
  · intro n hn
    have he := lower hd List.nodup_nil hF (by simp) hh hl (le_refl N)
    have h : n ∈ support xs.toFinset := by
      by_contra hm
      have := he (mem_sdiff.mpr ⟨mem_range.mpr hn,hm⟩)
      simp at this
    obtain ⟨x,hx,y,hy,he⟩ := mem_support.mp h
    rw [← hw]
    exact card_pos.mpr ⟨(x,y),mem_solutions.mpr ⟨⟨hx,hy⟩,he⟩⟩

lemma CompletePrefix.test {N C M D : ℕ} (h : CompletePrefix C N)
    (k : ℕ) (hm : M ≤ N) (hd : C ≤ D) : FiniteTest.test k D M := by
  obtain ⟨F,_,hr,hh⟩ := h
  refine ⟨_,mem_powerset.mpr (box_range ↑F M),?_⟩
  intro n hn
  have hn := mem_range.mp hn
  rw [(clipped ↑F hn).1]
  refine ⟨(hr n).trans hd,?_⟩
  have he : holes (box ↑F M) (n+1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hi
    have hi := mem_range.mp hl
    have hp := hh i (by omega)
    rw [← (clipped ↑F (by omega : i < M)).1] at hp
    obtain ⟨p,hp⟩ := card_pos.mp hp
    obtain ⟨⟨ha,hb⟩,hs⟩ := mem_solutions.mp hp
    exact hu (mem_support.mpr ⟨_,ha,_,hb,hs⟩)
  simp [he]

end Erdos749.Packed
