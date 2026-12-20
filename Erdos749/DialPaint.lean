import Erdos749.DialForeign

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {T : ℕ} {S : Finset ι}
variable {L : ι → Finset Ω} {c : Fin T} {a : ι}

def Rest (S : Finset ι) (L : ι → Finset Ω) (a : ι) :=
  S.filter fun b => b ≠ a ∧ Disjoint (L a) (L b)

omit [Fintype Ω] in
lemma rest_lt (ha : a ∈ S) (L : ι → Finset Ω) : Rest S L a ⊂ S :=
  (ssubset_iff_of_subset (filter_subset ..)).mpr
    ⟨a,ha,fun h => (mem_filter.mp h).2.1 rfl⟩

omit [Fintype Ω] in
lemma rest_size (ha : a ∈ S) (hs : ∀ i ∈ S, (L i).card ≤ 128)
    (hu : ∀ z, (S.filter fun i => z ∈ L i).card ≤ 2) :
    S.card ≤ (Rest S L a).card + 257 := by
  let A (z : Ω) := S.filter fun i => z ∈ L i
  have hc : ((L a).biUnion A).card ≤ 256 :=
    card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 (fun z _ => hu z)).trans (by
      rw [smul_eq_mul];have := hs a ha;omega))
  have hh : S ⊆ Rest S L a ∪ insert a ((L a).biUnion A) := by
    intro b hb
    by_cases h : b = a
    · exact mem_union_right _ (mem_insert.mpr (Or.inl h))
    by_cases ht : Disjoint (L a) (L b)
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,h,ht⟩)
    obtain ⟨z,hz,hb'⟩ := Finset.not_disjoint_iff.mp ht
    exact mem_union_right _ (mem_insert_of_mem
      (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hb,hb'⟩⟩))
  exact (card_le_card hh).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_insert_le ..).trans (by omega)) _))

def Win (L : ι → Finset Ω) (c : Fin T) (a : ι) (f : Ω → Fin T) :=
  ∀ z ∈ L a, f z = c

def lost (L : ι → Finset Ω) (c : Fin T) (S : Finset ι) :=
  univ.filter fun f => ¬∃ i ∈ S, Win L c i f

lemma lost_mem {f : Ω → Fin T} : f ∈ lost L c S ↔ ¬∃ i ∈ S, Win L c i f := by
  simp only [lost,mem_filter,mem_univ,true_and]

def stain (L : ι → Finset Ω) (a : ι) (c : Fin T) (f : Ω → Fin T) (z : Ω) :=
  if z ∈ L a then c else f z

omit [Fintype Ω] in
lemma stain_win (L : ι → Finset Ω) (a : ι) (c : Fin T) (f : Ω → Fin T) :
    Win L c a (stain L a c f) := fun _ hz => by simp [stain,hz]

lemma retain {f : Ω → Fin T} (hf : f ∈ lost L c (Rest S L a)) :
    stain L a c f ∈ lost L c (Rest S L a) := by
  apply lost_mem.mpr
  rintro ⟨b,hb,hg⟩
  apply lost_mem.mp hf
  refine ⟨b,hb,?_⟩
  intro z hz
  have he := Finset.disjoint_left.mp (mem_filter.mp hb).2.2.symm hz
  simpa only [stain,ite_eq_right he] using hg z hz

lemma saved (ha : a ∈ S) (L : ι → Finset Ω) (c : Fin T) :
    (lost L c (Rest S L a)).card ≤
    ((lost L c (Rest S L a)).card - (lost L c S).card) * T^(L a).card := by
  let A := lost L c (Rest S L a)
  let Y := (A \ lost L c S) ×ˢ (univ : Finset (↥(L a) → Fin T))
  have ht : lost L c S ⊆ A := by
    intro f hf
    apply lost_mem.mpr
    rintro ⟨b,hb,hg⟩
    exact lost_mem.mp hf ⟨b,(mem_filter.mp hb).1,hg⟩
  have hh : A.card ≤ Y.card := by
    apply card_le_card_of_injOn (fun f => (stain L a c f,fun z : ↥(L a) => f z.val))
    · intro f hf
      exact mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨retain hf,fun hg =>
        lost_mem.mp hg ⟨a,ha,stain_win L a c f⟩⟩,mem_univ _⟩
    intro f _ g _ he
    funext z
    by_cases hz : z ∈ L a
    · exact congrFun (congrArg Prod.snd he) ⟨z,hz⟩
    simpa [stain,hz] using congrFun (congrArg Prod.fst he) z
  simpa only [Y,card_product,card_sdiff_of_subset ht,card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe] using hh

end Erdos749.Dial
