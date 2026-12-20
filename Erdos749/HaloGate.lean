import Erdos749.HaloPartition

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

/-- A nonnegative localizer with a unit reserve on the first three levels.
All patterns below are *actual*, including the diagonal bit. -/
structure Gate (n L : ℕ) (q : M) : Prop where
  read : Reads L {n} {n/2} q
  nonnegative : ∀ F, Mosaic.Allowed L F → 0 ≤ q F
  reserve : ∀ F, Mosaic.Allowed L F → count n F ≤ 2 → 1 ≤ q F

lemma thin_state (h : State {m,n} X F) : State {m} X F :=
  ⟨h.1,fun t ht => h.2 t (by simp only [mem_singleton] at ht; simp [ht])⟩

lemma narrow (h : view T B F = view T B Y) (ht : A ⊆ T) (hb : U ⊆ B) :
    view A U F = view A U Y := by
  obtain ⟨h1,h2⟩ := view_eq.mp h
  refine view_eq.mpr ⟨?_,fun m hm => h2 _ (ht hm)⟩
  rw [← inter_eq_right.mpr hb,← inter_assoc,h1,inter_assoc]

lemma heard (he : extra m X = U) :
    Reads L {m,n} (insert (n/2) U) (atom {m,n} ∅ X) := by
  intro F Y _ _ hv
  have hh := narrow hv (A:={m}) (by simp) (subset_insert _ _)
  have he' : stable {m,n} X F ↔ stable {m,n} X Y := by
    unfold stable
    exact forall_congr' fun i => forall_congr' fun hi => by rw [(view_eq.mp hv).2 i hi]
  simp only [atom,State,detection he hh,he',disjoint_empty_left]

def floorTest (m n : ℕ) (C : Finset V) (b : M) : M :=
  ∑ X ∈ C, (subtotal C b X)^2 • atom {m,n} ∅ X

lemma floor_read (m n L N U) (b : M) :
    Reads L {m,n} (insert (n/2) U) (floorTest m n (mini N m U) b) := by
  intro F Y hf hy hv
  simp only [floorTest,Finset.sum_apply,Pi.smul_apply]
  refine sum_congr rfl fun X hx => ?_
  rw [heard (mini_iff.mp hx).2 F Y hf hy hv]

lemma Gate.reads (h : Gate n L q) (m N U) (b : M) :
    Reads L {m,n} (insert (n/2) U) (q * (Sextet.raw (mini N m U) b ^ 2)) := by
  intro F Y hf hy hv
  have hh := narrow hv (A:={m}) (by simp) (subset_insert _ _)
  have hq := h.read F Y hf hy (narrow hv (by simp) (by simp))
  simp only [Pi.mul_apply,hq,Pi.pow_apply,Sextet.raw,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 2
  refine sum_congr rfl fun X hx => ?_
  simp only [Marked.test,detection (mini_iff.mp hx).2 hh]

lemma mini_value (hx : X ∈ mini N m U) (hs : State {m} X F) (b : M) :
    Sextet.raw (mini N m U) b F = subtotal (mini N m U) b X := by
  simp only [Sextet.raw,subtotal,below,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_filter]
  refine sum_congr rfl fun Y hy => ?_
  simp only [Marked.test,on_event (mini_iff.mp hx).2 (mini_iff.mp hy).2 hs,
    mul_ite,mul_one,mul_zero]

lemma Gate.lower (h : Gate n L q) (m N U) (b : M) (hf : Mosaic.Allowed L F) :
    floorTest m n (mini N m U) b F ≤ (q * (Sextet.raw (mini N m U) b ^ 2)) F := by
  simp only [floorTest,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply]
  by_cases hh : ∃ X ∈ mini N m U, State {m,n} X F
  · obtain ⟨X,hx,hs⟩ := hh
    have hc : count n F ≤ 2 := by
      rw [count,← hs.2 n (by simp)]
      have := (short_iff.mp (mini_iff.mp hx).1).2
      have hh := no_more X n
      rw [Mosaic.r,ordered,count] at hh
      omega
    rw [sum_eq_single_of_mem X hx,atom,ite_eq_left ⟨hs,disjoint_empty_left _⟩,
      mini_value hx (thin_state hs) b,mul_one]
    · exact le_mul_of_one_le_left (sq_nonneg _) (h.reserve _ hf hc)
    intro Y hy hn
    rw [atom,ite_eq_right (fun hs' => hn (minimal (mini_block _ _ _ hy)
      (mini_block _ _ _ hx) (thin_state hs'.1) (thin_state hs))),mul_zero]
  rw [sum_eq_zero]
  · exact mul_nonneg (h.nonnegative _ hf) (sq_nonneg _)
  intro X hx
  rw [atom,ite_eq_right (fun h => hh ⟨X,hx,h.1⟩),mul_zero]

end Erdos749.Moment.Halo
