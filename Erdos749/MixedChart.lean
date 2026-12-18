import Erdos749.MixedEnergy

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Use disjoint blocks of letters of F. A word with every coordinate active
therefore gives k genuinely distinct ordered representations.
-/

variable {M k s q b : ℕ} {F : Finset ℕ}

abbrev Space (k M : ℕ) := Fin k × Fin (2*M)

def slots (_hF : F ⊆ range M) (e : Fin k × Fin s ≃ F) : Chart (Fin (2*M)) M k s :=
  fun n i a => ⟨M+n.val-(e (i,a)).val,by omega⟩

lemma slots_bound (hF : F ⊆ range M) (e : Fin k × Fin s ≃ F) :
    rowBound (slots hF e) (common F) := by
  intro n m i
  unfold meets common Width.delta countAt
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun p => ((e (i,p.1)).val,(e (i,p.2)).val)) ?_ ?_
  · rintro ⟨a,b⟩ hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(e (i,a)).property,(e (i,b)).property⟩,?_⟩
    have hh := congrArg Fin.val ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hp).2
    have := mem_range.mp (hF (e (i,a)).property)
    have := mem_range.mp (hF (e (i,b)).property)
    dsimp only [slots] at hh
    dsimp only [gap,drift]
    omega
  · intro p _ t _ he
    have hl := e.injective (Subtype.ext (show (e (i,p.1)).val = (e (i,t.1)).val from
      congrArg Prod.fst he))
    have hr := e.injective (Subtype.ext (show (e (i,p.2)).val = (e (i,t.2)).val from
      congrArg Prod.snd he))
    simp only [Prod.mk.injEq, true_and] at hl hr
    exact Prod.ext hl hr

variable [NeZero q]

def history (w : Mask (Space k M) q) :=
  ((univ : Finset (Fin (2*M))).filter (fun d => ∃ i, w (i,d) = 0)).image Fin.val

lemma history_range (w : Mask (Space k M) q) : history w ⊆ range (2*M) := by
  intro d hd
  obtain ⟨j,_,rfl⟩ := mem_image.mp hd
  exact mem_range.mpr j.isLt

lemma in_history {w : Mask (Space k M) q} {i : Fin k} {d : Fin (2*M)}
    (h : w (i,d) = 0) : d.val ∈ history w :=
  mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,i,h⟩,rfl⟩

lemma word_yields (hF : F ⊆ range M) (e : Fin k × Fin s ≃ F)
    {w : Mask (Space k M) q} {z : Words M k s}
    (h : ∀ x ∈ picks (slots hF e) z, w x = 0) :
    k ≤ ways (history w) F (M+z.1.val) := by
  let f (i : Fin k) := slots hF e z.1 i (z.2 i)
  have hc : k = (univ : Finset (Fin k)).card := by simp
  refine hc.trans_le (card_le_card_of_injOn
    (fun i => ((f i).val,(e (i,z.2 i)).val)) ?_ ?_)
  · intro i _
    have hw : w (i,f i) = 0 := h _ (mem_cells.mpr rfl)
    refine mem_solutions.mpr ⟨⟨in_history hw,(e (i,z.2 i)).property⟩,?_⟩
    dsimp only [f,slots]
    have := mem_range.mp (hF (e (i,z.2 i)).property)
    omega
  · intro i _ j _ he
    have hh := e.injective (Subtype.ext (show (e (i,z.2 i)).val = (e (j,z.2 j)).val from
      congrArg Prod.snd he))
    exact congrArg Prod.fst hh

end Erdos749.Mixed
