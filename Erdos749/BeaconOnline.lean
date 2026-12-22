import Erdos749.BeaconChoice

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Beacon
open Trellis Trident
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Real (exp log)
variable {Q S Ω V I : Type} [Fintype Q] [Fintype Ω] [Nonempty Ω]
  [AddCommGroup V] {b B : ℝ} {f : Ω → Finset V} {A : Finset (Finset V)}

def Meter (m : ℕ) (f : Ω → Finset V) (A : Finset (Finset V)) (b B : ℝ) : Prop :=
  ∀ s ∈ A, ∀ t, Light (fun w => (mixed s (f w) t : ℝ)) b (B*demand m s)

def debit (m : ℕ) (B : ℝ) (X Y : Finset V) (z : V) (u : ℝ) :=
  u * mixed X Y z - (exp u - 1) * (B*demand m X)

@[simp] lemma debit_zero (m : ℕ) (B : ℝ) (X Y : Finset V) (z : V) :
    debit m B X Y z 0 = 0 := by simp [debit]

lemma Meter.bound (h : Meter m f A b B) (X : Finset V) (z : V) (u : ℝ)
    (hu : 0 ≤ u) (hx : u ≠ 0 → X ∈ A) :
    (𝔼 w, exp (debit m B X (f w) z u / b)) ≤ 1 := by
  by_cases he : u = 0
  · simp [he]
  simp only [debit,sub_div,Real.exp_sub,← expect_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by rw [one_mul]; exact h X (hx he) z u hu)

omit [Nonempty Ω] in
lemma blend {a : I → ℝ} {s : Finset I} {x : I → Ω → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hs : ∑ i ∈ s, a i = 1)
    (hx : ∀ i ∈ s, (𝔼 w, exp (x i w)) ≤ 1) :
    (𝔼 w, exp (∑ i ∈ s, a i * x i w)) ≤ 1 := by
  have hh (w : Ω) : exp (∑ i ∈ s, a i * x i w) ≤ ∑ i ∈ s, a i * exp (x i w) := by
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
      (t:=s) (w:=a) (p:=fun i => x i w) ha hs (fun _ _ => Set.mem_univ _)
  apply (avg_le hh).trans
  rw [avg_sum]
  apply le_trans _ hs.le
  apply sum_le_sum
  intro i hi
  rw [← mul_expect]
  simpa using mul_le_mul_of_nonneg_left (hx i hi) (ha i hi)

/-- A cycle may query many correlated probes, with an arbitrary probability
distribution. Subtract the individual charges *before* applying Jensen. -/
theorem Meter.online [Fintype I] (h : Meter m f A b B) (hb : 0 < b)
    (start : S) (step : S → Ω → S)
    (X : S → Q → I → Finset V) (z : S → Q → I → V)
    (u a : S → Q → I → ℝ)
    (hu : ∀ s q i, 0 ≤ u s q i) (ha : ∀ s q i, 0 ≤ a s q i)
    (hs : ∀ s q, ∑ i, a s q i = 1)
    (hx : ∀ s q i, u s q i ≠ 0 → X s q i ∈ A) :
    ∃ (s : ℕ → S) (w : ℕ → Ω), s 0 = start ∧ (∀ i, s (i+1) = step (s i) (w i)) ∧
      ∀ n q, (∑ j ∈ range n, ∑ i, a (s j) q i *
        debit m B (X (s j) q i) (f (w j)) (z (s j) q i) (u (s j) q i))
          ≤ b*log (Fintype.card Q) := by
  let r (s : S) (w : Ω) (q : Q) :=
    ∑ i, a s q i * (debit m B (X s q i) (f w) (z s q i) (u s q i) / b)
  have he (s : S) (q : Q) : (𝔼 w, exp (r s w q)) ≤ 1 :=
    blend (x:=fun i w => debit m B (X s q i) (f w) (z s q i) (u s q i) / b)
      (fun i _ => ha s q i) (hs s q) (fun i _ => h.bound _ _ _ (hu s q i) (hx s q i))
  obtain ⟨s,w,h₀,h₁,h₂⟩ := follow start step r he
  refine ⟨s,w,h₀,h₁,fun n q => ?_⟩
  rw [mul_comm b,← div_le_iff₀ hb]
  simpa only [r,Finset.sum_div,mul_div_assoc] using h₂ n q

theorem Meter.play (h : Meter m f A b B) (hb : 0 < b)
    (start : S) (step : S → Ω → S)
    (X : S → Q → Finset V) (z : S → Q → V) (u : S → Q → ℝ)
    (hu : ∀ s q, 0 ≤ u s q) (hx : ∀ s q, u s q ≠ 0 → X s q ∈ A) :
    ∃ (s : ℕ → S) (w : ℕ → Ω), s 0 = start ∧ (∀ i, s (i+1) = step (s i) (w i)) ∧
      ∀ n q, (∑ j ∈ range n, debit m B (X (s j) q) (f (w j)) (z (s j) q) (u (s j) q))
          ≤ b*log (Fintype.card Q) := by
  simpa using h.online (I:=Unit) hb start step (fun s q _ => X s q)
    (fun s q _ => z s q) (fun s q _ => u s q) (fun _ _ _ => 1)
    (fun s q _ => hu s q) (by simp) (by simp) (fun s q _ => hx s q)

theorem Meter.sync (h : Meter m f A b B) (hb : 0 < b)
    (X : ℕ → Q → Finset V) (z : ℕ → Q → V) (u : ℕ → Q → ℝ)
    (hu : ∀ i q, 0 ≤ u i q) (hx : ∀ i q, u i q ≠ 0 → X i q ∈ A) :
    ∃ w : ℕ → Ω, ∀ n q, (∑ j ∈ range n,
      debit m B (X j q) (f (w j)) (z j q) (u j q)) ≤ b*log (Fintype.card Q) := by
  obtain ⟨s,w,hs,hs',hw⟩ := h.play hb 0 (fun i _ => i+1) X z u hu hx
  have he (i : ℕ) : s i = i := by
    induction i with
    | zero => exact hs
    | succ i ih => rw [hs',ih]
  exact ⟨w,by simpa only [he] using hw⟩

end Erdos749.Beacon
