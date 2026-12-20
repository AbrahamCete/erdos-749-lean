import Erdos749.ClaspClasses

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Clasp

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

lemma reduce_state (hu : extra m X = U) (hy : extra m Y = U) (hd : Disjoint Y e)
    (hs : State {m} (X ∪ e) F) : Y ⊆ F ↔ Y ⊆ X := by
  constructor
  · intro hY
    have hh : Y ⊆ X ∪ e := (detect hy).mpr ⟨hu ▸ (extra_sub _ _).trans subset_union_left,
      by rw [hs.2 m (mem_singleton_self _)];exact hits_grow hY _⟩
    exact fun i hi => (mem_union.mp (hh hi)).resolve_right (disjoint_left.mp hd hi)
  exact fun h => h.trans (subset_union_left.trans hs.1)

lemma state_unique (hx : X ∈ clan N m e U) (hy : Y ∈ clan N m e U)
    (h : State {m} (X ∪ e) F) (g : State {m} (Y ∪ e) F) : X = Y :=
  Subset.antisymm
    ((reduce_state (clan_iff.mp hy).2 (clan_iff.mp hx).2
      (free_iff.mp (clan_iff.mp hx).1).2 g).mp (subset_union_left.trans h.1))
    ((reduce_state (clan_iff.mp hx).2 (clan_iff.mp hy).2
      (free_iff.mp (clan_iff.mp hy).1).2 h).mp (subset_union_left.trans g.1))

lemma state_value (hx : X ∈ clan N m e U) (hs : State {m} (X ∪ e) F) (b : M) :
    Sextet.raw (clan N m e U) b F = subtotal (clan N m e U) b X := by
  simp only [Sextet.raw,subtotal,below,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_filter]
  refine sum_congr rfl fun Y hy => ?_
  simp only [Marked.test,reduce_state (clan_iff.mp hx).2 (clan_iff.mp hy).2
    (free_iff.mp (clan_iff.mp hy).1).2 hs,mul_ite,mul_one,mul_zero]

def bench (m : ℕ) (e : V) (C : Finset V) (b : M) : M :=
  ∑ X ∈ C, (subtotal C b X)^2 • atom {m} ∅ (X ∪ e)

lemma bench_bound (m N U e F) (b : M) : bench m e (clan N m e U) b F ≤
    (Marked.test e * (Sextet.raw (clan N m e U) b ^ 2)) F := by
  simp only [bench,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply]
  by_cases hh : ∃ X ∈ clan N m e U, State {m} (X ∪ e) F
  · obtain ⟨X,hx,hs⟩ := hh
    rw [sum_eq_single_of_mem X hx,atom,ite_eq_left ⟨hs,disjoint_empty_left _⟩,
      state_value hx hs b,mul_one,Marked.test,ite_eq_left (subset_union_right.trans hs.1),one_mul]
    intro Y hy hn
    rw [atom,ite_eq_right (fun hs' => hn (state_unique hy hx hs'.1 hs)),mul_zero]
  rw [sum_eq_zero]
  · apply mul_nonneg _ (sq_nonneg _);rw [Marked.test];split <;> norm_num
  intro X hx
  rw [atom,ite_eq_right (fun h => hh ⟨X,hx,h.1⟩),mul_zero]

lemma see_anchor (h : view {m} (U ∪ e) F = view {m} (U ∪ e) Y) :
    e ⊆ F ↔ e ⊆ Y := by
  have hh := Halo.narrow h (subset_refl _) (subset_union_right (s₁:=U))
  rw [← inter_eq_right,(view_eq.mp hh).1,inter_eq_right]

lemma bench_read (m N U e L) (b : M) :
    Reads L {m} (U ∪ e) (bench m e (clan N m e U) b) := by
  intro F Y _ _ hv
  have hh := Halo.narrow hv (subset_refl _) (subset_union_left (s₂:=e))
  simp only [bench,Finset.sum_apply,Pi.smul_apply]
  refine sum_congr rfl fun X hx => ?_
  simp only [atom,State,stable,mem_singleton,forall_eq,detection (clan_iff.mp hx).2 hh,
    (view_eq.mp hv).2 m (mem_singleton_self _),disjoint_empty_left,union_subset_iff,see_anchor hv]

lemma raw_read (m N U e L) (b : M) :
    Reads L {m} (U ∪ e) (Marked.test e * (Sextet.raw (clan N m e U) b ^ 2)) := by
  intro F Y _ _ hv
  have hh := Halo.narrow hv (subset_refl _) (subset_union_left (s₂:=e))
  simp only [Pi.mul_apply,Pi.pow_apply,Sextet.raw,Finset.sum_apply,Pi.smul_apply,
    Marked.test,see_anchor hv]
  congr 2
  refine sum_congr rfl fun X hx => ?_
  simp only [detection (clan_iff.mp hx).2 hh]

end Erdos749.Moment.Clasp
