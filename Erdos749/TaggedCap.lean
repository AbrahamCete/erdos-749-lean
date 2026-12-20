import Erdos749.TaggedChoice
import Erdos749.TaggedCode

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

/-! A violation among retained labels would have marked its first
large prime. Outside the active band there are only two prime orders. -/

variable (s : Scheme) {k l n : ℕ}

def total (w : s.Table) (u : s.Link k l) := s.code w u.1 + s.code w u.2
def group (w : s.Table) (d : s.Assignment) (k l n : ℕ) :=
  (s.links k l).filter fun u => s.Paired d u ∧ u.1.1 ∉ s.eraseList w d k ∧ s.total w u = n

variable {w : s.Table} {d : s.Assignment} {u v : s.Link k l}

lemma group_eq (hu : u ∈ s.group w d k l n) (hv : v ∈ s.group w d k l n) :
    s.code w u.1 + s.code w u.2 = s.code w v.1 + s.code w v.2 :=
  (mem_filter.mp hu).2.2.2.trans (mem_filter.mp hv).2.2.2.symm

lemma both_inj (hu : u ∈ s.group w d k l n) (hv : v ∈ s.group w d k l n) :
    (u.1.1 = v.1.1 → u = v) ∧ (u.2.1 = v.2.1 → u = v) := by
  have he := s.group_eq hu hv
  obtain ⟨ha,hb,_⟩ := mem_filter.mp hu
  obtain ⟨hc,hd,_⟩ := mem_filter.mp hv
  constructor
  · intro h
    have hh := s.chosen_unique hb.1 hd.1 h
    rw [hh] at he
    exact Prod.ext hh (s.code_inj (mem_product.mp ha).2 (mem_product.mp hc).2
      (Nat.add_left_cancel he))
  · intro h
    have hh := s.chosen_unique hb.2 hd.2 h
    rw [hh] at he
    exact Prod.ext (s.code_inj (mem_product.mp ha).1 (mem_product.mp hc).1
      (Nat.add_right_cancel he)) hh

lemma inactive_cap (hl : l ≤ k) (h : ¬s.Active k l) : (s.group w d k l n).card ≤ 2 := by
  rcases (s.group w d k l n).eq_empty_or_nonempty with hh|⟨a,ha⟩
  · simp [hh]
  apply le_trans _ (card_le_two (a := s.raw a) (b := ((s.raw a).2,(s.raw a).1)))
  apply card_le_card_of_injOn s.raw
  · intro b hb
    have hh := s.inactive_pair h (mem_filter.mp hb).1 (mem_filter.mp ha).1
      (s.low_z hl (s.group_eq hb ha))
    simpa only [mem_coe,mem_insert,mem_singleton] using hh
  · exact fun _ hu _ hv he => (s.both_inj hu hv).1 (congrArg (fun x : ℕ × ℕ => x.1) he)

lemma forbidden (hl : l < k) (h : s.Active k l) (F : s.Batch k l)
    (hf : ∀ i, F i ∈ s.group w d k l n) (hi : Function.Injective F) : False := by
  have hc : s.Clean F :=
    ⟨fun i j he => hi ((s.both_inj (hf i) (hf j)).1 he),
      fun i j he => hi ((s.both_inj (hf i) (hf j)).2 he)⟩
  have hm : F ∈ s.hits w k l := by
    refine mem_filter.mpr ⟨tuples_mem.mpr fun i => (mem_filter.mp (hf i)).1,hc,fun i => ?_⟩
    have he := s.group_eq (hf 0) (hf i.succ)
    exact s.mem_fibre.mpr ⟨(mem_filter.mp (hf _)).1,s.low_z hl.le he,s.high_Y he⟩
  apply (mem_filter.mp (hf 0)).2.2.1
  apply mem_biUnion.mpr
  refine ⟨l,mem_filter.mpr ⟨mem_range.mpr hl,h⟩,?_⟩
  exact mem_image.mpr ⟨F,mem_filter.mpr ⟨hm,fun i => (mem_filter.mp (hf i)).2.1⟩,rfl⟩

theorem group_cap (hl : l ≤ k) (hk : s.cutoff ≤ k) :
    (s.group w d k l n).card ≤ s.g := by
  by_cases h : s.Active k l
  · have hh : l < k := lt_of_le_of_ne hl (by
      rintro rfl
      exact s.diagonal (by have := s.cutoff_ge; omega) h)
    by_contra! hcard
    have h₀ : Fintype.card (Fin (s.g+1)) ≤ Fintype.card ↥(s.group w d k l n) := by
      simpa using hcard
    obtain ⟨F⟩ := Function.Embedding.nonempty_of_card_le h₀
    exact s.forbidden hh h (fun i => (F i).val) (fun i => (F i).property)
      (fun _ _ he => F.injective (Subtype.ext he))
  · exact (s.inactive_cap hl h).trans s.mult

end Erdos749.Tagged.Scheme
