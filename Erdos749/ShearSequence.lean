import Erdos749.ShearChoice
import Erdos749.ShearCode

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-! Assemble the retained prime labels as one infinite bounded-sum set.
The cap is on all targets, not just those inside a construction horizon. -/

open AdditiveCombinatorics
variable {k l n : ℕ} {w : Table}

def seq (w : Table) : Set ℕ := {a | ∃ k ≥ 256, ∃ p ∈ saved w k, a = code w k p}

def present (w : Table) (k l : ℕ) (u : Links) := u.1 ∈ saved w k ∧ u.2 ∈ saved w l

def value (w : Table) (k l : ℕ) (u : Links) : Links := (code w k u.1,code w l u.2)

def oriented (w : Table) (n : ℕ) :=
  (fibers (seq w) n).filter fun z =>
    ∃ k l, 256 ≤ l ∧ l ≤ k ∧ ∃ u, present w k l u ∧ z = value w k l u

lemma present.labels_mem {u : Links} (h : present w k l u) : u ∈ labels k l :=
  mem_product.mpr ⟨(mem_sdiff.mp h.1).1,(mem_sdiff.mp h.2).1⟩

lemma forbidden {u v z : Links} (hl : 256 ≤ l) (hk : l ≤ k)
    (hu : present w k l u) (hv : present w k l v) (hz : present w k l z)
    (he : code w k u.1 + code w l u.2 = code w k v.1 + code w l v.2)
    (he' : code w k u.1 + code w l u.2 = code w k z.1 + code w l z.2)
    (hd : different (u,v,z)) : False := by
  have ht : (u,v,z) ∈ candidates k l :=
    candidate_iff.mpr ⟨hu.labels_mem,mem_filter.mpr ⟨hv.labels_mem,low_x hk he⟩,
      mem_filter.mpr ⟨hz.labels_mem,low_x hk he'⟩,hd⟩
  have hh : trouble w k l (u,v,z) := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,high_Y he i hi,high_Y he' i hi⟩
  have hm : (u,v,z) ∈ charged w k l := mem_filter.mpr ⟨ht,hh⟩
  apply (mem_sdiff.mp hu.1).2
  rw [eraseList,mem_biUnion]
  refine ⟨l,mem_Icc.mpr ⟨hl,hk⟩,?_⟩
  rw [mem_image]
  exact ⟨(u,v,z),hm,rfl⟩

lemma oriented_rep {u : Links} (h : u ∈ oriented w n) :
    ∃ k l, 256 ≤ l ∧ l ≤ k ∧ ∃ a, present w k l a ∧ u = value w k l a ∧
      code w k a.1 + code w l a.2 = n := by
  obtain ⟨hf,k,l,hl,hk,a,ha,rfl⟩ := mem_filter.mp h
  exact ⟨_,_,hl,hk,a,ha,rfl,(mem_fibers.mp hf).1⟩

lemma small_ne {u v : Links} (h : value w k l u ≠ value w k l v)
    (he : code w k u.1 + code w l u.2 = code w k v.1 + code w l v.2) : u.2 ≠ v.2 := by
  intro hh
  rw [hh] at he
  exact h (Prod.ext (Nat.add_right_cancel he) (congrArg (code w l) hh))

theorem oriented_cap (w n) : (oriented w n).card ≤ 2 := by
  by_contra! h
  obtain ⟨u,v,z,hu,hv,hz,h₁,h₂,h₃⟩ := two_lt_card_iff.mp h
  obtain ⟨k,l,hl,hk,a,ha,rfl,ha'⟩ := oriented_rep hu
  obtain ⟨K,L,_,hK,b,hb,rfl,hb'⟩ := oriented_rep hv
  obtain ⟨K',L',_,hK',c,hc,rfl,hc'⟩ := oriented_rep hz
  obtain ⟨rfl,rfl⟩ := lengths hk hK (ha'.trans hb'.symm)
  obtain ⟨rfl,rfl⟩ := lengths hk hK' (ha'.trans hc'.symm)
  exact forbidden hl hk ha hb hc (ha'.trans hb'.symm) (ha'.trans hc'.symm)
    ⟨small_ne h₁ (ha'.trans hb'.symm),small_ne h₂ (ha'.trans hc'.symm),
      small_ne h₃ (hb'.trans hc'.symm)⟩

theorem ordered_cap (w n) : sumRep (seq w) n ≤ 4 := by
  have hh : fibers (seq w) n ⊆ oriented w n ∪ (oriented w n).image Prod.swap := by
    rintro ⟨a,b⟩ hu
    obtain ⟨he,⟨k,hk,p,hp,rfl⟩,l,hl,q,hq,rfl⟩ := mem_fibers.mp hu
    rcases le_total l k with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,k,l,hl,h,(p,q),⟨hp,hq⟩,rfl⟩)
    · have ht := mem_fibers.mp hu
      exact mem_union_right _ (mem_image.mpr ⟨(code w l q,code w k p),mem_filter.mpr
        ⟨mem_fibers.mpr ⟨(Nat.add_comm _ _).trans he,ht.2.2,ht.2.1⟩,l,k,hk,h,(q,p),⟨hq,hp⟩,rfl⟩,rfl⟩)
  rw [sumRep_eq]
  exact (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add (oriented_cap _ _) (card_image_le.trans (oriented_cap _ _))))

lemma box_lower {N : ℕ} (hk : 256 ≤ k) (hw : (eraseList w k).card < quota k) (hn : base k ≤ N) :
    keep k ≤ (box (seq w) N).card := by
  apply (saved_many hk hw).trans
  apply card_le_card_of_injOn (code w k)
  · intro p hp
    exact mem_box.mpr ⟨(code_lt _ _ _).trans_le hn,k,hk,p,hp,rfl⟩
  · intro p hp q hq he
    exact code_inj hk (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1 he

theorem shell_theorem : ∃ A : Set ℕ, (∀ n, sumRep A n ≤ 4) ∧
    ∀ k ≥ 256, ∀ N ≥ base k, keep k ≤ (box A N).card := by
  obtain ⟨w,hw⟩ := array_choice
  exact ⟨seq w,ordered_cap w,fun k hk _ hn => box_lower hk (hw k hk) hn⟩

end Erdos749.Shear
