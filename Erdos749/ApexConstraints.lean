import Erdos749.ApexReplay

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

open Packets
variable {whole : Bool}

/-- The entire family of *anchored* prefix constraints, including
the first one. No asymptotics, tolerance or slack in this condition. -/
def Allowed (k n : ℕ) (H : V) :=
  H ⊆ range n ∧ ∀ i ∈ range n, k*(H ∩ range (i+1)).card ≤ i+1

def Bounds (whole : Bool) (C n : ℕ) (F : V) :=
  ∀ m, (m < n ∨ whole = true) → Mosaic.r F m ≤ C

def Local (whole : Bool) (k C n : ℕ) (T : V) (f : Script) :=
  ∀ F ⊆ range n, ∀ H, Allowed k n H →
    (∀ m ∈ T, (m < n ∨ whole = true) → Mosaic.r F m ≤ C) →
    (∀ m ∈ T, m < n → (m ∈ H ↔ m ∈ holes F n)) → 0 ≤ f F H

lemma allowed_empty (k n) : Allowed k n ∅ := by simp [Allowed]

lemma holes_cut (F : V) (hh : m ≤ n) : holes F n ∩ range m = holes F m := by
  ext i
  constructor
  · intro hi
    obtain ⟨hg,he⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨he,(mem_sdiff.mp hg).2⟩
  intro hi
  obtain ⟨hg,he⟩ := mem_sdiff.mp hi
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨range_mono hh hg,he⟩,hg⟩

lemma allowed_holes (F k n) : Allowed k n (holes F n) ↔
    ∀ i ∈ range n, k*(holes F (i+1)).card ≤ i+1 := by
  refine ⟨fun h i hi => ?_,fun h => ⟨sdiff_subset,fun i hi => ?_⟩⟩
  · simpa only [holes_cut F (show i+1 ≤ n from mem_range.mp hi)] using h.2 _ hi
  rw [holes_cut F (mem_range.mp hi)]
  exact h _ hi

lemma ways_real (F : V) (i) : ways F F i = Mosaic.r F i := by
  have he : solutions F F i =
      (antidiagonal i).filter (fun t => t.1 ∈ (F : Set ℕ) ∧ t.2 ∈ (F : Set ℕ)) := by
    ext t
    simp [mem_solutions,Finset.HasAntidiagonal.mem_antidiagonal,and_comm]
  rw [ways,he,Mosaic.r,sumRep_def]
  apply congrArg Finset.card
  ext p
  simp only [mem_filter,mem_coe]

lemma exact_test (k C n) : FiniteTest.test k C n ↔
    ∃ F ⊆ range n, Bounds false C n F ∧ Allowed k n (holes F n) := by
  unfold FiniteTest.test
  constructor
  · rintro ⟨F,hF,h⟩
    refine ⟨F,mem_powerset.mp hF,?_,(allowed_holes _ _ _).mpr (fun i hi => (h i hi).2)⟩
    intro m hm
    rw [← ways_real]
    exact (h m (mem_range.mpr (hm.resolve_right (by decide)))).1
  rintro ⟨F,hF,hb,ha⟩
  refine ⟨F,mem_powerset.mpr hF,fun m hm => ?_⟩
  rw [ways_real]
  exact ⟨hb m (Or.inl (mem_range.mp hm)),(allowed_holes _ _ _).mp ha m hm⟩

lemma Local.valid {f : Script} (h : Local whole k C n T f) (hf : F ⊆ range n)
    (hb : Bounds whole C n F) (ha : Allowed k n (holes F n)) :
    0 ≤ actual n f F := h F hf _ ha (fun i _ => hb i) (fun _ _ _ => Iff.rfl)

lemma Local.empty {f : Script} (h : Local whole k C n T f) (hf : Check C n T F) :
    0 ≤ f F ∅ := by
  refine h F hf.1 ∅ (allowed_empty _ _) (fun i hi _ => (hf.2 _ hi).1) ?_
  intro m hm hlt
  have he : m ∈ support F := by
    obtain ⟨i,hi,j,hj,hij⟩ := mem_image₂.mp (Mosaic.rpos ((hf.2 _ hm).2 hlt))
    exact mem_support.mpr ⟨i,hi,j,hj,hij⟩
  exact ⟨fun g => False.elim (notMem_empty _ g),fun g => False.elim ((mem_sdiff.mp g).2 he)⟩

end Erdos749.Moment.Apex
