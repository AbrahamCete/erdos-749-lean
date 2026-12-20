import Erdos749.TaggedCap

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

open AdditiveCombinatorics

variable (s : Scheme) {k l n N : ℕ}

def point (d : s.Assignment) (k p : ℕ) : s.Point k := (p,fun i => d (k,p,i))
def number (w : s.Table) (d : s.Assignment) (k p : ℕ) := s.code w (s.point d k p)

def seq (w : s.Table) (d : s.Assignment) : Set ℕ :=
  {a | ∃ k ≥ s.cutoff, ∃ p ∈ s.saved w d k, a = s.number w d k p}

def value (w : s.Table) (u : s.Link k l) : Pair := (s.code w u.1,s.code w u.2)
def oriented (w : s.Table) (d : s.Assignment) (n : ℕ) :=
  (fibers (s.seq w d) n).filter fun z =>
    ∃ k ≥ s.cutoff, ∃ l ≤ k, ∃ u ∈ s.group w d k l n, z = s.value w u

variable {w : s.Table} {d : s.Assignment} {p q : ℕ}

lemma group_points (hp : p ∈ s.saved w d k) (hq : q ∈ s.saved w d l)
    (he : s.number w d k p + s.number w d l q = n) :
    (s.point d k p,s.point d l q) ∈ s.group w d k l n := by
  refine mem_filter.mpr ⟨s.mem_links.mpr ⟨(mem_sdiff.mp hp).1,(mem_sdiff.mp hq).1⟩,
    ⟨fun _ => rfl,fun _ => rfl⟩,(mem_sdiff.mp hp).2,he⟩

lemma oriented_cap (w d n) : (s.oriented w d n).card ≤ s.g := by
  rcases (s.oriented w d n).eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  obtain ⟨_,k,hk,l,hl,u,hu,_⟩ := mem_filter.mp ha
  have he : s.oriented w d n ⊆ (s.group w d k l n).image (s.value w) := by
    intro b hb
    obtain ⟨_,K,_,L,hL,v,hv,rfl⟩ := mem_filter.mp hb
    have hh := (mem_filter.mp hu).2.2.2.trans (mem_filter.mp hv).2.2.2.symm
    obtain ⟨rfl,rfl⟩ := s.lengths hl hL (a := u.1) (b := u.2) (c := v.1) (d := v.2)
      (w := w) hh
    exact mem_image_of_mem _ hv
  exact (card_le_card he).trans (card_image_le.trans (s.group_cap hl hk))

theorem ordered_cap (w d n) : sumRep (s.seq w d) n ≤ 2*s.g := by
  have hh : fibers (s.seq w d) n ⊆ s.oriented w d n ∪ (s.oriented w d n).image Prod.swap := by
    rintro ⟨a,b⟩ hu
    obtain ⟨he,⟨k,hk,p,hp,rfl⟩,l,hl,q,hq,rfl⟩ := mem_fibers.mp hu
    rcases le_total l k with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,k,hk,l,h,_,s.group_points hp hq he,rfl⟩)
    · have ht := mem_fibers.mp hu
      have hh := (Nat.add_comm _ _).trans he
      exact mem_union_right _ (mem_image.mpr ⟨(s.number w d l q,s.number w d k p),
        mem_filter.mpr ⟨mem_fibers.mpr ⟨hh,ht.2.2,ht.2.1⟩,l,hl,k,h,_,s.group_points hq hp hh,rfl⟩,rfl⟩)
  rw [sumRep_eq,two_mul]
  exact (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add (s.oriented_cap _ _ _) (card_image_le.trans (s.oriented_cap _ _ _))))

lemma box_lower (hk : s.cutoff ≤ k) (hw : (s.eraseList w d k).card < s.keep k)
    (hn : s.B^k ≤ N) : s.keep k ≤ (box (s.seq w d) N).card := by
  apply (s.saved_many hk hw).trans
  apply card_le_card_of_injOn (s.number w d k)
  · intro p hp
    exact mem_box.mpr ⟨(s.code_lt _ _).trans_le hn,k,hk,p,hp,rfl⟩
  · intro p hp q hq he
    have hh := s.code_inj (w := w) (a := s.point d k p) (c := s.point d k q)
      (s.mem_pool.mpr (mem_sdiff.mp hp).1) (s.mem_pool.mpr (mem_sdiff.mp hq).1) he
    exact congrArg (fun x : s.Point k => x.1) hh

theorem finite_set (N : ℕ) : ∃ A : Set ℕ, (∀ n, sumRep A n ≤ 2*s.g) ∧
    ∀ k ≥ s.cutoff, k ≤ N → s.keep k ≤ (box A (s.B^k)).card := by
  obtain ⟨w,d,h⟩ := s.finite_choice N
  exact ⟨s.seq w d,s.ordered_cap w d,fun _ hk hn => s.box_lower hk (h _ hk hn) le_rfl⟩

end Erdos749.Tagged.Scheme
