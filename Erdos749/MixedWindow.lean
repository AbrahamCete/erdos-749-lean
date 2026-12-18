import Erdos749.MixedChoice

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Pass from one window to a response of arbitrary span. Requiring a
self cap makes the energy hypothesis hereditary; only one dense window
of the response is needed, and its location is irrelevant.
-/

variable {M k s q b : ℕ} {F : Finset ℕ}

variable {D S T : Finset ℕ} {L C H : ℕ}

lemma subwindow (hm : 0 < M) (hl : 0 < L)
    (hf : F ⊆ range (L*M)) (hc : L*H ≤ F.card) :
    ∃ S ⊆ range M, S.card = H ∧ ∃ t, translate S t ⊆ F := by
  let f (x : ℕ) := x/M
  have hh : Set.MapsTo f F (range L) :=
    fun _ hx => mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (mem_range.mp (hf hx)))
  obtain ⟨i,hi⟩ : ∃ i, H ≤ (F.filter fun x => f x = i).card := by
    by_contra! h
    have hu := sum_lt_sum_of_nonempty (show (range L).Nonempty from ⟨0,mem_range.mpr hl⟩) (fun i _ => h i)
    rw [← card_eq_sum_card_fiberwise hh, sum_const, smul_eq_mul,card_range] at hu
    exact hu.not_ge hc
  obtain ⟨U,hu,hc'⟩ := exists_subset_card_eq hi
  have he (x) (hx : x ∈ U) : x%M + M*i = x := by
    rw [← (mem_filter.mp (hu hx)).2]
    exact Nat.mod_add_div x M
  refine ⟨U.image (·%M),?_,?_,M*i,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hm)
  · rw [card_image_of_injOn, hc']
    intro x hx y hy h
    exact (he _ hx).symm.trans ((congrArg (· + M*i) h).trans (he _ hy))
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [he _ hz]
    exact (mem_filter.mp (hu hz)).1

lemma ways_shift {t u : ℕ} (hD : translate D t ⊆ S) (hF : translate F u ⊆ T)
    (n : ℕ) : ways D F n ≤ ways S T (n+t+u) := by
  refine card_le_card_of_injOn (fun p => (p.1+t,p.2+u)) ?_ ?_
  · intro p hp
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hp
    exact mem_solutions.mpr ⟨⟨hD (mem_image_of_mem _ hx),hF (mem_image_of_mem _ hy)⟩,
      by dsimp; omega⟩
  · intro x _ y _ h
    simpa [Prod.ext_iff] using h

/-- All responses of the stated size and self cap suffer a large
mixed coefficient. Nothing is assumed about how they were chosen. -/
def hard (D : Finset ℕ) (N H C k : ℕ) :=
  ∀ F ⊆ range N, H ≤ F.card → (∀ n, ways F F n ≤ C) → ∃ n, k ≤ ways D F n

theorem good.hard {B : ℝ} (hd : good M k s q b B D) (hm : 0 < M) (hl : 0 < L)
    (hC : C ≤ B) : hard D (L*M) (L*(k*s)) C k := by
  intro F hf hc hF
  obtain ⟨U,hu,hc',t,ht⟩ := subwindow hm hl hf hc
  have he : BoundedRep U B := by
    intro n
    rw [← ways_eq]
    exact (Nat.cast_le.mpr ((ways_shift ht ht n).trans (hF _))).trans hC
  obtain ⟨n,hn⟩ := hd.2.2.2 _ hu hc' (Width.addEnergy_le he)
  have hz : translate D 0 ⊆ D := by simp [translate]
  exact ⟨_, hn.trans (ways_shift hz ht _)⟩

theorem hard.weaken {N N' H' C' : ℕ} (hd : hard D N H C k) (hs : D ⊆ S)
    (hn : N' ≤ N) (hh : H ≤ H') (hc : C' ≤ C) : hard S N' H' C' k := by
  intro F hf h hF
  obtain ⟨n,hn⟩ := hd F (hf.trans (range_mono hn)) (hh.trans h) (fun n => (hF n).trans hc)
  exact ⟨n,hn.trans (ways_mono hs Subset.rfl _)⟩

end Erdos749.Mixed
