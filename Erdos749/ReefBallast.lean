import Erdos749.ReefSwing

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

/-- Triangular integer elimination. A block with a highest new label
is paid for by a reservoir containing only earlier blocks. -/
def Bill (Q : Finset (Fin n) → Prop) (L : Layout n) :=
  ∀ I ∈ L, Q I

lemma Bill.nil (Q : Finset (Fin n) → Prop) : Bill Q [] := by simp [Bill]

lemma Bill.add {Q : Finset (Fin n) → Prop} {L R : Layout n} (h : Bill Q L)
    (g : Bill Q R) : Bill Q (L++R) :=
  fun i hi => (List.mem_append.mp hi).elim (h i) (g i)

lemma Bill.more {Q : Finset (Fin n) → Prop} {I : Finset (Fin n)} {L : Layout n}
    (h : Bill Q L) (hi : Q I) : Bill Q (I::L) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact hi
  · exact h _ hj

def Balanced (Q : Finset (Fin n) → Prop) (S : Finset (Fin n)) :=
  ∃ L D : Layout n, Bill Q L ∧ Bill Q D ∧
    ∀ i, census L i = census D i + if i ∈ S then 2 else 0

lemma Balanced.strip {Q : Finset (Fin n) → Prop} {S T : Finset (Fin n)}
    (i : Fin n) (hs : i ∈ S) (ht : i ∈ T) (hq : Q T)
    (ha : Balanced Q (S.erase i)) (hb : Balanced Q (T.erase i)) : Balanced Q S := by
  obtain ⟨A,B,hA,hB,he⟩ := ha
  obtain ⟨C,D,hC,hD,hf⟩ := hb
  refine ⟨T::(A++D),B++C,(hA.add hD).more hq,hB.add hC,?_⟩
  intro j
  rw [census_cnt,census_append,census_append,he,hf]
  by_cases hj : j=i
  · subst j; simp [hs,ht]
  · simp [hj];omega

/-- An exact positive/negative expansion of any submask in a
downward-closed set, with no division by the prime factors. -/
theorem signed {Q : Finset (Fin n) → Prop} (level : Fin n → ℕ)
    (mask : Fin n → Finset (Fin n))
    (base : ∀ i, i ∈ mask i)
    (lower : ∀ i j, j ∈ mask i → j ≠ i → level j < level i)
    (E : Finset (Fin n)) (closed : ∀ i ∈ E, mask i ⊆ E)
    (good : ∀ i ∈ E, Q (mask i)) (S : Finset (Fin n)) (hs : S ⊆ E) : Balanced Q S := by
  induction E using Finset.strongInductionOn generalizing S with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|hne
    · have he : S = ∅ := by simpa using hs
      exact ⟨[],[],Bill.nil _,Bill.nil _,by simp [he]⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image E level hne
    have hc (j) (hj : j ∈ E.erase i) : mask j ⊆ E.erase i := by
      obtain ⟨hn,hj'⟩ := mem_erase.mp hj
      intro x hx
      refine mem_erase.mpr ⟨?_,closed j hj' hx⟩
      rintro rfl
      exact (not_lt.mpr (hmax _ hj')) (lower _ _ hx hn.symm)
    have hr := ih _ (erase_ssubset hi) hc (fun j hj => good j (mem_erase.mp hj).2)
    by_cases h : i ∈ S
    · exact Balanced.strip i h (base i) (good i hi)
        (hr _ (erase_subset_erase _ hs)) (hr _ (erase_subset_erase _ (closed i hi)))
    · exact hr _ (fun j hj => mem_erase.mpr ⟨by rintro rfl;exact h hj,hs hj⟩)

end Erdos749.Reef
