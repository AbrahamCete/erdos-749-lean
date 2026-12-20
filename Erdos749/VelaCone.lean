import Erdos749.VelaSupply

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Vela

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

  {μ β : ℝ}
  {w : Draw}

variable {h : ℕ → ℝ} {d' : ℕ} {η : ℝ} {goal : (ℕ → ℝ) → Prop}

/-- At fixed real slacks, allow coverage and the comparison of the
actual hole indicator with the declared cost, in addition to the cap,
squares, bit assignments, and joint patch tests. -/
inductive Cone (s d L : ℕ) (h : ℕ → ℝ) : M → Prop
  | old {P : M} : Clasp.Cone s d L P → Cone s d L h P
  | cover {P : M} {n : ℕ} : Exposure.Polynomial 5 L P → n < L →
      Cone s d L h (P^2 * Shield.hits8 n - (1-h n) • (P^2))
  | demand {n : ℕ} : n < L → Cone s d L h ((fun _ => h n) - Exposure.miss n)
  | add {P Q : M} : Cone s d L h P → Cone s d L h Q → Cone s d L h (P+Q)
  | scale {P : M} {c : ℝ} : 0 ≤ c → Cone s d L h P → Cone s d L h (c • P)

lemma rounded_real (F : V) (n) : 1 - Exposure.miss n F ≤ Shield.hits8 n F := by
  simp only [Shield.hits8,Pi.add_apply,strict,Shield.D,Exposure.miss,ordered]
  split
  · rw [sub_self]; positivity
  next hn => rw [sub_zero]; exact_mod_cast (show 1 ≤ count n F + diag n F by omega)

lemma Cone.sound (hq : Cone s d' L h q) (hF : Mosaic.Allowed L F)
    (hf : ∀ n < L, Exposure.miss n F ≤ h n) : 0 ≤ q F := by
  induction hq with
  | old hp => exact hp.sound hF
  | @cover P n _ hn =>
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
    rw [sub_nonneg,mul_comm (1-h n)]
    exact mul_le_mul_of_nonneg_left ((sub_le_sub_left (hf n hn) 1).trans (rounded_real F n)) (sq_nonneg _)
  | demand hn => exact sub_nonneg.mpr (hf _ hn)
  | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | scale hh _ ih => exact mul_nonneg hh ih

lemma Level.positive (hp : Level s d' L h ψ) (hq : Cone s d' L h q) : 0 ≤ ψ q := by
  induction hq with
  | old hh => exact hp.toClasp.positive hh
  | cover hh hn =>
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    exact (hp.hit5 hh hn).1
  | demand hn => rw [map_sub,hp.unit,sub_nonneg]; exact (hp.actual _ hn).2
  | add _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂
  | scale hh _ ih => rw [map_smul,smul_eq_mul]; exact mul_nonneg hh ih

/-- A separate contradiction may be selected at *every* real slack
vector violating the proposed conclusion. Identities only have to
hold on globally capped subsets. -/
def Proof (s d L : ℕ) (goal : (ℕ → ℝ) → Prop) :=
  ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n ∧ h n ≤ 1) → ¬ goal h →
    ∃ (b : ℝ) (P : M), b < 0 ∧ Cone s d L h P ∧ ∀ F, Mosaic.Allowed L F → P F = b

theorem Proof.sound (hp : Proof s d' L goal) (hF : F ⊆ range L)
    (hc : ∀ n, sumRep (↑F : Set ℕ) n ≤ 8) : goal (fun n => Exposure.miss n F) := by
  by_contra ht
  obtain ⟨b,P,hb,hp',he⟩ := hp _ (fun n => by unfold Exposure.miss;split <;> norm_num) ht
  exact hb.not_ge ((hp'.sound ⟨hF,hc⟩ (fun _ _ => le_rfl)).trans (he F ⟨hF,hc⟩).le)

theorem Proof.dual (hc : Proof s d' L goal) (hp : Level s d' L h ψ) : goal h := by
  by_contra ht
  obtain ⟨b,P,hb,hp',he⟩ := hc _ hp.slack ht
  have hh : ψ P = ψ (fun _ => b) := hp.support he
  rw [hp.unit] at hh
  exact hb.not_ge ((hp.positive hp').trans hh.le)

end Erdos749.Moment.Vela
