import Erdos749.LocalizeFour

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! A dual bound for the actual ordered-hole objective. Arbitrary
marked minorants, global sums of squares and cap multipliers are allowed. -/

variable {a : Coin} {h : ℕ → ℝ} {N L : ℕ} {b : ℝ} {ψ : M →ₗ[ℝ] ℝ} {f : M}

inductive Cone (L : ℕ) : M → Prop
  | square {P} : Exposure.Polynomial 4 L P → Cone L (P^2)
  | lower {P} (n) : Exposure.Polynomial 3 L P → Cone L (P^2 * strict n)
  | upper {P} (n) : Exposure.Polynomial 3 L P → Cone L ((4:ℝ) • (P^2) - P^2 * strict n)
  | add {P Q} : Cone L P → Cone L Q → Cone L (P+Q)
  | scale {P} {c : ℝ} : 0 ≤ c → Cone L P → Cone L (c • P)

lemma Cone.sound (hf : Cone L f) {F : V} (hc : ∀ n, sumRep (↑F : Set ℕ) n ≤ 9) :
    0 ≤ f F := by
  induction hf with
  | square => rw [Pi.pow_apply]; exact sq_nonneg _
  | lower n =>
    rw [Pi.mul_apply,Pi.pow_apply]
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  | @upper P n =>
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,smul_eq_mul]
    rw [mul_comm (4:ℝ)]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left ((cap n F).2 (hc n)) (sq_nonneg _))
  | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | scale hc _ ih => exact mul_nonneg hc ih

lemma LevelFour.positive (hp : LevelFour L h ψ) (hf : Cone L f) : 0 ≤ ψ f := by
  induction hf with
  | square hh => exact hp.square hh
  | lower n hh => exact hp.lower hh n
  | upper n hh =>
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_nonneg.mpr (hp.upper hh n)
  | add _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂
  | scale hc _ ih => rw [map_smul,smul_eq_mul]; exact mul_nonneg hc ih

def Proof (N L : ℕ) (b : ℝ) :=
  ∃ (f : ℕ → M) (P : M), (∀ n < L, Minorant N L n (f n)) ∧ Cone L P ∧
    ∀ F ⊆ range L, (∑ n ∈ range L, f n F) = b + P F

theorem Proof.sound (hp : Proof N L b) (hN : N ≤ L) {F : V}
    (hF : F ⊆ range L) (hc : ∀ n, sumRep (↑F : Set ℕ) n ≤ 9) :
    b ≤ ((range N).filter (fun n => sumRep (↑F : Set ℕ) n = 0)).card := by
  obtain ⟨f,P,hf,hP,he⟩ := hp
  have hh : (range L).filter (· < N) = range N := by ext; simp; omega
  calc
    _ ≤ b + P F := le_add_of_nonneg_right (hP.sound hc)
    _ = _ := (he _ hF).symm
    _ ≤ ∑ n ∈ range L, if n < N then Exposure.miss n F else 0 :=
      sum_le_sum fun n hn => (hf n (mem_range.mp hn)).2 _ ⟨hF,hc n⟩
    _ = _ := by rw [← sum_filter,hh]; unfold Exposure.miss; rw [sum_boole]

lemma Proof.dual (hc : Proof N L b) (hN : N ≤ L) (hr : Ready a h)
    (hp : LevelFour L h (Octa.E a (range L))) :
    b ≤ ∑ n ∈ range N, h n := by
  obtain ⟨f,P,hf,hP,he⟩ := hc
  have hh : Octa.E a (range L) (∑ n ∈ range L, f n) =
      Octa.E a (range L) ((fun _ => b) + P) := by
    apply Octa.cong
    intro F hF
    simpa only [Finset.sum_apply,Pi.add_apply] using he F hF
  rw [map_sum,map_add,constant] at hh
  have ht : (range L).filter (· < N) = range N := by ext; simp; omega
  calc
    _ ≤ b + Octa.E a (range L) P := le_add_of_nonneg_right (hp.positive hP)
    _ = _ := hh.symm
    _ ≤ ∑ n ∈ range L, if n < N then h n else 0 :=
      sum_le_sum fun n hn => hr.one (mem_range.mp hn) (hf n (mem_range.mp hn))
    _ = _ := by rw [← sum_filter,ht]

theorem no_level_four (hN : 512^5 ≤ N) (hL : N ≤ L) (hc : Proof N L b) :
    b ≤ 199*(N:ℝ)^(4/5:ℝ) := by
  obtain ⟨a,h,hr,hf,hs⟩ := witness hN
  exact (hc.dual hL hr (hf L)).trans hs

end Erdos749.Moment.Localize
