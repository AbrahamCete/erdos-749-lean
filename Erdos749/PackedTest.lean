import Erdos749.PackedOrder

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Packed

open Erdos749.Packets Erdos749.FiniteTest

theorem certify {N C k s t : ℕ} {xs ys : List ℕ}
    (hs : s ≤ 4095) (hx : shape anyPoint xs s N = true)
    (hy : shape (late k) ys t N = true)
    (hc : capped N N C xs) (hl : covered N xs ys) :
    test k C N := by
  obtain ⟨hd,hF,hcard⟩ := ordered hx
  obtain ⟨he,hG,_⟩ := ordered hy
  have hh := hcard.trans_le hs
  refine ⟨_,mem_powerset.mpr hF,?_⟩
  intro i hi
  have hi := mem_range.mp hi
  refine ⟨upper hd hF hh (by omega) hc hi,?_⟩
  exact (Nat.mul_le_mul_left k (card_le_card (lower hd he hF hG hh hl hi))).trans (sparse hy)

def Fast (C N : ℕ) :=
  ∃ F ⊆ range N, (∀ n, sumRep ↑F n ≤ C) ∧ ∀ n ≤ N, n ≤ (F.filter (· < n)).card^2

theorem certify_growth {N C s : ℕ} {xs : List ℕ} (hs : s ≤ 4095) (hsq : N ≤ s^2)
    (hx : shape early xs s N = true) (hc : capped (2*N) N C xs) : Fast C N := by
  obtain ⟨hd,hF,hcard⟩ := ordered hx
  refine ⟨_, hF, ?_, fun _ hn => enough hx (hn.trans hsq)⟩
  intro n
  have h := @signals xs.toFinset ↑xs.toFinset n (fun _ _ => Iff.rfl)
  rw [← h.1]
  by_cases hn : n < 2*N
  · exact upper hd hF (hcard.trans_le hs) le_rfl hc hn
  · by_contra! h
    obtain ⟨t,ht⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
    obtain ⟨⟨hl,hr⟩,he⟩ := mem_solutions.mp ht
    exact hn (mem_range.mp (support_range hF (mem_support.mpr ⟨_,hl,_,hr,he⟩)))

lemma Fast.mono {N M C D : ℕ} (h : Fast C N) (hM : M ≤ N) (hC : C ≤ D) :
    Fast D M := by
  obtain ⟨F,_,hr,hm⟩ := h
  let G := F.filter (· < M)
  have hg : G ⊆ F := filter_subset _ _
  refine ⟨G,fun _ hi => mem_range.mpr (mem_filter.mp hi).2,?_,?_⟩
  · intro n
    rw [← (@signals G ↑G n (fun _ _ => Iff.rfl)).1]
    apply (ways_mono hg hg n).trans
    rw [(@signals F ↑F n (fun _ _ => Iff.rfl)).1]
    exact (hr n).trans hC
  · intro n hn
    have he : G.filter (· < n) = F.filter (· < n) := by
      ext i
      simp only [G,mem_filter]
      grind
    rw [he]
    exact hm n (hn.trans hM)

end Erdos749.Packed
