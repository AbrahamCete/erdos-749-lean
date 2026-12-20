import Erdos749.CoupledDecode

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

/-! Distinct upper vertices always have different primary primes in
a common fibre. For a fine enough low prefix the same holds below. -/

variable (P : Plan) {k l n : ℕ} {w : P.s.Table} {d : P.Assignment}
  {u v : P.s.Link k l}

lemma upper_distinct (hl : l < k) (hu : u ∈ P.group w d k l n) (hv : v ∈ P.group w d k l n)
    (he : u.1.1 = v.1.1) : u = v := by
  apply P.raw_inj hl hu hv
  refine Prod.ext he ?_
  have h := P.s.align_low (u := u) (v := v) (P.s.low_z hl.le (P.group_eq hu hv))
  apply P.s.shell_inj (P.s.mem_links.mp (mem_filter.mp hu).1).2
    (P.s.mem_links.mp (mem_filter.mp hv).1).2
  intro i hi
  have := h i hi
  rw [he] at this
  exact Nat.add_left_cancel this

lemma lower_distinct (hl : l < k) (hw : P.Wide k l)
    (hu : u ∈ P.group w d k l n) (hv : v ∈ P.group w d k l n)
    (he : u.2.1 = v.2.1) : u = v := by
  have h := P.s.align_low (u := u) (v := v) (P.s.low_z hl.le (P.group_eq hu hv))
  have hs := P.s.selected k
  have h₁ := (P.s.mem_links.mp (mem_filter.mp hu).1).1
  have h₂ := (P.s.mem_links.mp (mem_filter.mp hv).1).1
  have ht : P.s.P k < P.s.D^l := by
    rw [P.s.D_power]
    exact Nat.pow_lt_pow_right (by norm_num) hw
  apply P.upper_distinct hl hu hv
  apply P.s.digits_inj (hs.prime _ h₁).pos (hs.prime _ h₂).pos
    ((hs.size _ h₁).trans_lt ht) ((hs.size _ h₂).trans_lt ht) (hs.common _ h₁ _ h₂)
  intro i hi
  have := h i hi
  rw [he] at this
  exact Nat.add_right_cancel this

lemma compatible {F : P.s.Batch k l} (hf : ∀ i, F i ∈ P.group w d k l n) :
    P.Compatible d F := by
  refine ⟨(fun i => P.tag w d (F i).1,fun j => P.tag w d (F (P.lower j)).2),?_,?_⟩
  · exact mem_product.mpr ⟨tuples_mem.mpr fun i => P.clean_sub w k
      (P.decode (mem_filter.mp (hf i)).2.1).1,tuples_mem.mpr fun j => P.clean_sub w l
      (P.decode (mem_filter.mp (hf (P.lower j))).2.2.1).1⟩
  · exact ⟨fun i => (P.decode (mem_filter.mp (hf i)).2.1).2,
      fun j => (P.decode (mem_filter.mp (hf (P.lower j))).2.2.1).2⟩

lemma forbidden (hl : l < k) (h : P.s.Active k l) (F : P.s.Batch k l)
    (hf : ∀ i, F i ∈ P.group w d k l n) (hi : Function.Injective F) : False := by
  have hc : P.Separated F :=
    ⟨fun i j he => hi (P.upper_distinct hl (hf i) (hf j) he),
      fun hw i j he => hi (P.lower_distinct hl hw (hf i) (hf j) he)⟩
  have hm : F ∈ P.hits w k l := by
    refine mem_filter.mpr ⟨tuples_mem.mpr fun i => (mem_filter.mp (hf i)).1,hc,fun i => ?_⟩
    have he := P.group_eq (hf 0) (hf i.succ)
    exact P.s.mem_fibre.mpr ⟨(mem_filter.mp (hf _)).1,P.s.low_z hl.le he,P.s.high_Y he⟩
  apply (mem_sdiff.mp (mem_filter.mp (hf 0)).2.1).2
  exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_range.mpr hl,h⟩,
    mem_image.mpr ⟨F,mem_filter.mpr ⟨hm,P.compatible hf⟩,rfl⟩⟩

lemma raw_orders (hl : l ≤ k) (h : ¬P.s.Active k l) :
    ((P.group w d k l n).image P.s.raw).card ≤ 2 := by
  rcases (P.group w d k l n).eq_empty_or_nonempty with hh|⟨a,ha⟩
  · simp [hh]
  apply le_trans _ (card_le_two (a := P.s.raw a) (b := ((P.s.raw a).2,(P.s.raw a).1)))
  apply card_le_card
  intro b hb
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
  have hh := P.s.inactive_pair h (mem_filter.mp hc).1 (mem_filter.mp ha).1
    (P.s.low_z hl (P.group_eq hc ha))
  simpa only [mem_insert,mem_singleton] using hh

theorem unequal_cap (hl : l < k) : (P.group w d k l n).card ≤ P.s.g := by
  by_cases h : P.s.Active k l
  · by_contra! hcard
    have h₀ : Fintype.card (Fin (P.s.g+1)) ≤ Fintype.card ↥(P.group w d k l n) := by
      simpa using hcard
    obtain ⟨F⟩ := Function.Embedding.nonempty_of_card_le h₀
    exact P.forbidden hl h (fun i => (F i).val) (fun i => (F i).property)
      (fun _ _ he => F.injective (Subtype.ext he))
  · have hh := P.raw_orders (w := w) (d := d) (n := n) hl.le h
    rw [card_image_of_injOn (fun _ hu _ hv he => P.raw_inj hl hu hv he)] at hh
    exact hh.trans P.s.mult

end Erdos749.Coupled.Plan
