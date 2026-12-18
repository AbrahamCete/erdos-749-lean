import Erdos749.Tangent
import Erdos749.Setup

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-! Passage between the full ordered representation function and a finite box. -/

def box (A : Set ℕ) (N : ℕ) := (range N).filter (· ∈ A)
def fibers (A : Set ℕ) (s : ℕ) :=
  (antidiagonal s).filter (fun p : Pair => p.1 ∈ A ∧ p.2 ∈ A)
def preCount (A : Set ℕ) (N : ℕ) : ℝ := (box A N).card

@[simp] lemma mem_box {A : Set ℕ} {N a : ℕ} :
    a ∈ box A N ↔ a < N ∧ a ∈ A := by simp [box]

lemma box_range (A : Set ℕ) (N : ℕ) : box A N ⊆ range N := filter_subset _ _

@[simp] lemma mem_fibers {A : Set ℕ} {s : ℕ} {p : Pair} :
    p ∈ fibers A s ↔ p.1 + p.2 = s ∧ p.1 ∈ A ∧ p.2 ∈ A := by
  simp [fibers, mem_antidiagonal]

lemma sumRep_eq (A : Set ℕ) (s : ℕ) : sumRep A s = (fibers A s).card :=
  sumRep_def A s

lemma sumRep_pos {A : Set ℕ} {s : ℕ} : 0 < sumRep A s ↔ s ∈ A + A := by
  rw [sumRep_eq, card_pos, Set.mem_add]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨h, hx, hy⟩ := mem_fibers.mp hp
    exact ⟨p.1,hx,p.2,hy,h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨(x,y),mem_fibers.mpr ⟨h,hx,hy⟩⟩

lemma even_away {A : Set ℕ} {s : ℕ} (h : ∀ a ∈ A, a+a ≠ s) :
    ∃ k : ℕ, sumRep A s = 2*k := by
  let S := fibers A s
  let lt := fun p : Pair => p.1 < p.2
  have he : (S.filter lt).card = (S.filter (fun p => ¬ lt p)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      simp only [mem_filter, lt, S, mem_fibers, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨by omega, hp.1.2.2, hp.1.2.1⟩, by omega⟩
    · intro p hp
      simp only [mem_filter, lt, S, mem_fibers, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      have := h p.1 hp.1.2.1
      exact ⟨⟨by omega, hp.1.2.2, hp.1.2.1⟩, by omega⟩
  refine ⟨(S.filter lt).card, ?_⟩
  rw [sumRep_eq, ← card_filter_add_card_filter_not lt, ← he, two_mul]

lemma sub_fibers (A : Set ℕ) (s N : ℕ) :
    ((pairs (box A N)).filter (fun p => total p = s)) ⊆ fibers A s := by
  intro p hp
  simp only [mem_filter, pairs, mem_product, mem_box] at hp
  exact mem_fibers.mpr ⟨hp.2,hp.1.1.2,hp.1.2.2⟩

lemma reps_le (A : Set ℕ) (s N : ℕ) :
    reps (box A N) s ≤ sumRep A s := by
  rw [reps, countAt, sumRep_eq]
  exact_mod_cast card_le_card (sub_fibers A s N)

lemma reps_eq (A : Set ℕ) {s N : ℕ} (hs : s < N) :
    reps (box A N) s = sumRep A s := by
  rw [reps, countAt, sumRep_eq]
  apply congrArg (fun S : Finset Pair => (S.card:ℝ))
  refine Subset.antisymm (sub_fibers _ _ _) ?_
  intro p hp
  obtain ⟨he,hx,hy⟩ := mem_fibers.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_box.mpr ⟨by omega,hx⟩,
    mem_box.mpr ⟨by omega,hy⟩⟩,he⟩

def GlobalCap (A : Set ℕ) (C : ℝ) : Prop := ∀ n : ℕ, (sumRep A n : ℝ) ≤ C

lemma GlobalCap.box {A : Set ℕ} {C : ℝ} (hc : GlobalCap A C) (N : ℕ) :
    BoundedRep (Erdos749.box A N) C := fun s => (reps_le A s N).trans (hc s)

lemma GlobalCap.nn {A : Set ℕ} {C : ℝ} (hc : GlobalCap A C) : 0 ≤ C :=
  (Nat.cast_nonneg _).trans (hc 0)

lemma global_of_eventual {A : Set ℕ} {C : ℝ}
    (h : ∀ᶠ n in atTop, (sumRep A n : ℝ) ≤ C) :
    ∃ D : ℝ, GlobalCap A D := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨max C (∑ i ∈ range M, (sumRep A i : ℝ)), fun n => ?_⟩
  by_cases hn : M ≤ n
  · exact (hM n hn).trans (le_max_left _ _)
  · exact (single_le_sum (f := fun i => (sumRep A i : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_range.mpr (not_le.mp hn))).trans (le_max_right _ _)

lemma cap_of_bigO {A : Set ℕ} (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ)))) :
    ∃ D : ℝ, GlobalCap A D := by
  obtain ⟨C,hC⟩ := h.exists_pos
  apply global_of_eventual (C := C)
  simpa [Real.norm_eq_abs] using hC.2.bound

lemma preCount_le (A : Set ℕ) (N : ℕ) : preCount A N ≤ (N:ℝ) := by
  unfold preCount
  exact_mod_cast (card_le_card (box_range A N)).trans_eq (card_range _)

lemma preCount_nn (A : Set ℕ) (N : ℕ) : 0 ≤ preCount A N := Nat.cast_nonneg _

lemma preCount_sq {A : Set ℕ} {C : ℝ} (hc : GlobalCap A C) (N : ℕ) :
    preCount A N ^ 2 ≤ 2 * C * N := by
  have h := sum_reps (box_range A N) (fun _ => 1)
  simp only [pairs, sum_const, card_product, nsmul_eq_mul, Nat.cast_mul,
    mul_one] at h
  rw [preCount, sq, h]
  apply (sum_le_sum (s := range (2*N)) fun i _ => hc.box N i).trans
  simp [mul_comm, mul_left_comm]

lemma partial_eq (A : Set ℕ) (N : ℕ) :
    A.partialDensity Set.univ N = preCount A N / N := by
  have he : A ∩ Set.Iio N = ↑(box A N) := by ext; simp [and_comm]
  have hI : Set.Iio N = ↑(range N) := by ext; simp
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, he]
  simp only [hI, Set.ncard_coe_finset, preCount, card_range]

end Erdos749
