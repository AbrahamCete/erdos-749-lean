import Erdos749.AmpExpense

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Amp

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {K t J : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}

/-! The converse uses only a decomposition of one relevant prefix.
The colours need not form a disjoint partition or be fixed in time. -/

lemma harvest (ht : 0 < t) (hd : (1:ℝ)/2 ≤ (B+B).partialDensity Set.univ (t^4)) :
    t^2 ≤ 2*(box B (t^4)).card := by
  rw [partial_eq,le_div_iff₀ (by positivity : 0 < (↑(t^4:ℕ):ℝ))] at hd
  have hh : (↑(t^4:ℕ):ℝ) ≤ 2*preCount B (t^4)^2 := by
    linarith only [hd,sumset_upper B (t^4)]
  have he : t^4 ≤ 2*(box B (t^4)).card^2 := by unfold preCount at hh; exact_mod_cast hh
  have hh' : (t^2)^2 ≤ (2*(box B (t^4)).card)^2 := by
    rw [← pow_mul,mul_pow]
    norm_num
    omega
  exact le_of_not_gt fun h => hh'.not_gt (Nat.pow_lt_pow_left h (by decide))

lemma largest (hb : coloured (box B N) K) (hk : 0 < K) :
    ∃ T ⊆ box B N, (∀ n, ways T T n ≤ 2) ∧ (box B N).card ≤ 2*K*T.card := by
  obtain ⟨C,hc,h⟩ := hb
  let S := fun i => (box B N).filter (· ∈ C i)
  have he : box B N ⊆ pool K S := by
    intro x hx
    obtain ⟨i,hi,hu⟩ := h x hx
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hu⟩⟩
  have hn := card_pos.mp ((ink_card K).symm ▸ show 0 < 2*K by positivity)
  obtain ⟨i,hi,hm⟩ := exists_max_image (inks K) (fun j => (S j).card) hn
  refine ⟨S i,filter_subset _ _,Fourth.subset_cap (hc i hi) (fun _ hx => (mem_filter.mp hx).2),?_⟩
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (fun j hj => hm j hj)).trans_eq (by rw [sum_const,ink_card,smul_eq_mul])

lemma restrict (hb : coloured B K) (hs : A ⊆ B) : coloured A K := by
  obtain ⟨C,hc,h⟩ := hb
  exact ⟨C,hc,fun x hx => h x (hs hx)⟩

lemma high (ht : 0 < t) (h : Fourth.test D (4*K) t)
    (hk : 0 < K) (hb : coloured (box B (t^4)) K)
    (hd : (1:ℝ)/2 ≤ (B+B).partialDensity Set.univ (t^4)) :
    ∃ n : ℕ, t^4 ≤ n ∧ n < Fourth.reach (4*K) t ∧
      t < 512*(4*K)^2*mixed D (box B (t^4)) n := by
  obtain ⟨T,hs,hc,hh⟩ := largest hb hk
  have hu : t^2 ≤ 4*K*T.card := (harvest ht hd).trans
    ((Nat.mul_le_mul_left _ hh).trans_eq (by ring))
  simpa only [zero_add] using h T (hs.trans (box_range _ _)) (fun n => (hc n).trans
    (by decide)) hu (box B (t^4)) 0 (fun _ hx => by rw [zero_add]; exact hs hx)

end Erdos749.Trap.Amp
