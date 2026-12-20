import Erdos749.SextetInversion

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

lemma detect (he : extra n X = U) :
    X ⊆ F ↔ U ⊆ F ∧ hits n X ⊆ hits n F := by
  constructor
  · intro hx
    exact ⟨he ▸ (extra_sub n X).trans hx,hits_grow hx _⟩
  rintro ⟨hu,hh⟩ i hi
  by_cases hc : i ∈ spine n X
  · obtain ⟨_,j,hj,hne,hij⟩ := core_iff.mp hc
    by_cases h : i < j
    · have hJ : n-i = j := by omega
      exact (mem_filter.mp (hh (mem_filter.mpr
        ⟨(slot n i).mpr (by omega),hi,by rwa [hJ]⟩))).2.1
    have hI : n-j = i := by omega
    have h0 := (mem_filter.mp (hh (mem_filter.mpr
        ⟨(slot n j).mpr (by omega),hj,by rwa [hI]⟩))).2.2
    rwa [hI] at h0
  exact hu (he ▸ mem_sdiff.mpr ⟨hi,hc⟩)

lemma detection {G : V} (he : extra n X = U) (hv : view {n} U F = view {n} U G) :
    X ⊆ F ↔ X ⊆ G := by
  obtain ⟨hh,hg⟩ := view_eq.mp hv
  rw [detect he,detect he,hg n (mem_singleton_self _)]
  have he' : U ⊆ F ↔ U ⊆ G := by rw [← inter_eq_right,hh,inter_eq_right]
  rw [he']

lemma raw_read (n L N U) (b : M) : Reads L {n} U (raw (block N n U) b ^ 2) := by
  intro F G _ _ hv
  simp only [Pi.pow_apply,raw,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  refine sum_congr rfl fun X hx => ?_
  unfold Marked.test
  simp only [detection (block_iff.mp hx).2 hv]

lemma atom_read (L) (he : extra n X = U) : Reads L {n} U (atom {n} ∅ X) := by
  intro F G _ _ hv
  simp only [atom,State,stable,mem_singleton,forall_eq,detection he hv,
    (view_eq.mp hv).2 n (mem_singleton_self _),disjoint_empty_left,and_true]

lemma on_event (hx : extra n X = U) (hy : extra n Y = U) (hs : State {n} X F) :
    Y ⊆ F ↔ Y ⊆ X := by
  rw [detect hy,detect hy,hs.2 n (mem_singleton_self _)]
  have hh : U ⊆ X := hx ▸ extra_sub n X
  rw [and_iff_right hh,and_iff_right (hh.trans hs.1)]

lemma value (hx : X ∈ block N n U) (hs : State {n} X F) (b : M) :
    raw (block N n U) b F = subtotal (block N n U) b X := by
  simp only [raw,subtotal,below,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_filter]
  refine sum_congr rfl fun Y hy => ?_
  simp only [Marked.test,on_event (block_iff.mp hx).2 (block_iff.mp hy).2 hs,
    mul_ite,mul_one,mul_zero]

lemma minimal (hx : X ∈ block N n U) (hy : Y ∈ block N n U)
    (hs : State {n} X F) (ht : State {n} Y F) : X = Y :=
  Subset.antisymm
    ((on_event (block_iff.mp hy).2 (block_iff.mp hx).2 ht).mp hs.1)
    ((on_event (block_iff.mp hx).2 (block_iff.mp hy).2 hs).mp ht.1)

def lower (n : ℕ) (C : Finset V) (b : M) : M :=
  ∑ X ∈ C, (subtotal C b X)^2 • atom {n} ∅ X

lemma lower_read (n L N U) (b : M) : Reads L {n} U (lower n (block N n U) b) := by
  intro F G hf hg hv
  simp only [lower,Finset.sum_apply,Pi.smul_apply]
  refine sum_congr rfl fun X hx => ?_
  rw [atom_read L (block_iff.mp hx).2 F G hf hg hv]

lemma lower_bound (n N U F) (b : M) :
    lower n (block N n U) b F ≤ (raw (block N n U) b F)^2 := by
  simp only [lower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hh : ∃ X ∈ block N n U, State {n} X F
  · obtain ⟨X,hx,hs⟩ := hh
    rw [sum_eq_single_of_mem X hx,atom,ite_eq_left ⟨hs,disjoint_empty_left _⟩,
      value hx hs b,mul_one]
    intro Y hy hn
    rw [atom,ite_eq_right (fun h => hn (minimal hy hx h.1 hs)),mul_zero]
  rw [sum_eq_zero]
  · exact sq_nonneg _
  intro X hx
  rw [atom,ite_eq_right (fun h => hh ⟨X,hx,h.1⟩),mul_zero]

end Erdos749.Moment.Sextet
