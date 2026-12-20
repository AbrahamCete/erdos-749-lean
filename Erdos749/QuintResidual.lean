import Erdos749.QuintSingle

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

variable {X Y S T : V} {n i : ℕ} {a : Coin} {δ ε : ℝ} {B : Finset V}

def Main (X Y : V) := ∃ n, Core n X ∧ Core n Y

structure Rest (X Y : V) : Prop where
  clean : Disjoint X Y
  small : Y.card ≤ 5
  large : 8 ≤ X.card + Y.card
  mirror : Mirror (X ∪ Y)
  other : ¬ Main X Y

lemma Rest.pic (g : Rest X Y) (hn : Sym n (X ∪ Y)) : Site n X Y :=
  ⟨g.clean,g.small,hn⟩

lemma Rest.paired (h : Control a δ ε) (hx : X.card ≤ 5) (ha : wt a X ≠ 0)
    (g : Rest X Y) (hn : Sym n (X ∪ Y)) (hb : Loose n Y = ∅) :
    Core n Y ∧ a.total n ≤ ε := by
  have he : Even n Y := by
    simpa [free,hb] using free_even hn
  have hd : (X ∪ Y) \ Y = X := by
    ext z
    refine Iff.trans Finset.mem_sdiff ?_
    rw [mem_union]
    have hne : z ∈ X → z ∉ Y := fun hz => disjoint_left.mp g.clean hz
    tauto
  have hf := hn.sdiff he.1
  rw [hd] at hf
  have hy : Y.card = 4 := by have := he.size; have := g.small; have := g.large; omega
  refine ⟨⟨he,hy⟩,?_⟩
  have hh : ¬Even n X := by
    intro hm
    have := hm.size
    exact g.other ⟨n,⟨hm,by have := g.large; omega⟩,he,hy⟩
  have hmid : ∃ i ∈ X, 2*i = n := by
    by_contra! hne
    exact hh ⟨hf,hne⟩
  obtain ⟨i,hi,rfl⟩ := hmid
  exact h.light i (alive ha hi)

lemma few_charge (h : Control a δ ε) (hx : X.card ≤ 5) (ha : wt a X ≠ 0)
    (hb : ∀ F ∈ B, Rest X F ∧ Sym n (X ∪ F)) :
    ∑ F ∈ B, wt a F ≤ 13*ε := by
  rw [← sum_filter_add_sum_filter_not B (fun F => Loose n F = ∅)]
  have first : ∑ F ∈ B with Loose n F = ∅, wt a F ≤ ε := by
    have e (F) (hF : F ∈ B.filter (fun F => Loose n F = ∅)) :
        Core n F ∧ a.total n ≤ ε := by
      obtain ⟨hF,b⟩ := mem_filter.mp hF
      exact (hb F hF).1.paired h hx ha (hb F hF).2 b
    rcases (B.filter (fun F => Loose n F = ∅)).eq_empty_or_nonempty with f|⟨F,hF⟩
    · rw [f,sum_empty]; exact h.positive.le
    apply (pair_price (fun F hF => (e F hF).1)).trans
    have ht : 0 ≤ a.total n := sum_nonneg fun _ _ => a.prob_pos _ _
    nlinarith [(e F hF).2,h.le]
  have second : ∑ F ∈ B with ¬Loose n F = ∅, wt a F ≤ 12*ε := by
    refine local_charge h (X := X) (n := n) (fun F hF =>
      (hb F (mem_filter.mp hF).1).1.pic (hb F (mem_filter.mp hF).1).2) ?_ h.positive.le
    intro F hF
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_filter.mp hF).2
    exact (per_item a hi).trans (h.point i)
  linarith

lemma residual (h : Control a δ ε) (hx : X.card ≤ 5) (ha : wt a X ≠ 0)
    (hb : ∀ F ∈ B, Rest X F) : ∑ F ∈ B, wt a F ≤ 400*ε := by
  rcases B.eq_empty_or_nonempty with he|⟨F,hF⟩
  · rw [he,sum_empty]
    have := h.positive
    positivity
  have hl : 3 ≤ X.card := by have := (hb _ hF).large; have := (hb _ hF).small; omega
  have ex (Y) : ∃ n, Y ∈ B → Sym n (X ∪ Y) := by
    by_cases q : Y ∈ B
    · obtain ⟨n,g⟩ := (hb _ q).mirror
      exact ⟨n,fun _ => g⟩
    · exact ⟨0,fun r => (q r).elim⟩
  choose t ht using ex
  have near (n) : ∑ Y ∈ B with t Y = n, wt a Y ≤ 13*ε := by
    apply few_charge (n := n) h hx ha
    intro Y hY
    obtain ⟨hY₀,rfl⟩ := mem_filter.mp hY
    exact ⟨hb Y hY₀,ht Y hY₀⟩
  have far (n) (hn : n ∉ few X) :
      ∑ Y ∈ B with t Y = n, wt a Y ≤ 12*cross a X n := by
    have hh (Y) (hY : Y ∈ B.filter (fun Y => t Y = n)) : Site n X Y := by
      obtain ⟨hY₀,rfl⟩ := mem_filter.mp hY
      exact (hb Y hY₀).pic (ht Y hY₀)
    exact local_charge h hh (fun Y hY => across (hh Y hY) hl hn) (cross_pos _ _ _)
  let I := B.image t
  have hg (Y) (hy : Y ∈ B) : t Y ∈ I := mem_image_of_mem _ hy
  rw [← sum_fiberwise_of_maps_to hg,← sum_filter_add_sum_filter_not I (· ∈ few X)]
  refine le_trans (add_le_add (sum_le_sum (fun n _ => near n))
    (sum_le_sum (fun n hn => far n (mem_filter.mp hn).2))) ?_
  rw [sum_const,nsmul_eq_mul,← Finset.mul_sum]
  have hs : (I.filter (· ∈ few X)).card ≤ 25 := by
    apply (card_le_card (show I.filter (· ∈ few X) ⊆ few X from
      fun _ hy => (mem_filter.mp hy).2)).trans
    exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hx hx)
  have he : 0 < ε := h.positive
  have hm := mul_le_mul_of_nonneg_right (show ((I.filter (· ∈ few X)).card:ℝ) ≤ 25 by
    exact_mod_cast hs) (by positivity : 0 ≤ 13*ε)
  linarith only [hm,he,cross_all h hx (I.filter (fun i => i ∉ few X))]

end Erdos749.Moment.Quint
