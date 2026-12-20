import Erdos749.ShieldLevel

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa Erdos749.Moment.Prism
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Shield

/-! No asymptotic density gap is certifiable even with the integer-rounded
cap, a full cubic localizer and arbitrary marked hole minorants. -/

open Exposure
variable {h : ℕ → ℝ} {N L : ℕ} {b : ℝ} {ψ : M →ₗ[ℝ] ℝ} {f : M}

inductive Cone (L : ℕ) : M → Prop
  | square {P} : Exposure.Polynomial 4 L P → Cone L (P^2)
  | lower {P} (n) : Exposure.Polynomial 3 L P → Cone L (P^2 * Localize.strict n)
  | diag {P} (n) : Exposure.Polynomial 3 L P → Cone L (P^2 * D n)
  | comp {P} (n) : Exposure.Polynomial 3 L P → Cone L (P^2 - P^2 * D n)
  | upper {P} (n) : Exposure.Polynomial 3 L P → Cone L ((4:ℝ) • (P^2) - P^2 * hits8 n)
  | add {P Q} : Cone L P → Cone L Q → Cone L (P+Q)
  | scale {P} {c : ℝ} : 0 ≤ c → Cone L P → Cone L (c • P)

lemma Cone.sound (hf : Cone L f) {F : V} (hc : ∀ n, sumRep (↑F : Set ℕ) n ≤ 8) :
    0 ≤ f F := by
  induction hf with
  | square => rw [Pi.pow_apply]; exact sq_nonneg _
  | lower n =>
    rw [Pi.mul_apply,Pi.pow_apply]
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  | diag n =>
    rw [Pi.mul_apply,Pi.pow_apply]
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  | comp n =>
    rw [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (sq_nonneg _) (by
      unfold D Moment.diag; split <;> norm_num))
  | @upper P n =>
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,smul_eq_mul]
    rw [mul_comm (4:ℝ)]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left ((cap n F).2 (hc n)) (sq_nonneg _))
  | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | scale hc _ ih => exact mul_nonneg hc ih

lemma Level.positive (hp : Level L h ψ) (hf : Cone L f) : 0 ≤ ψ f := by
  induction hf with
  | square hh => exact hp.square hh
  | lower n hh => exact hp.lower hh n
  | diag n hh => exact (hp.diagonal hh n).1
  | comp n hh =>
    rw [map_sub]
    exact sub_nonneg.mpr (hp.diagonal hh n).2
  | upper n hh =>
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_nonneg.mpr (hp.even hh n)
  | add _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂
  | scale hc _ ih => rw [map_smul,smul_eq_mul]; exact mul_nonneg hc ih

def Minorant8 (N L n : ℕ) (f : M) :=
  MarkedPoly n L f ∧ ∀ F, Budget 8 n L F → f F ≤ if n < N then Exposure.miss n F else 0

lemma Level.one (hp : Level L h ψ) {n : ℕ} (hn : n < L) (hf : Minorant8 N L n f) :
    ψ f ≤ if n < N then h n else 0 := by
  obtain ⟨v,hv,he,hr⟩ := hp.local_law n hn
  rw [hr f hf.1]
  split_ifs with hh
  · exact (hv.mono (fun F hF => by simpa [hh] using hf.2 F hF)).trans he
  rw [← v.const 0]
  exact hv.mono fun F hF => by simpa [hh] using hf.2 F hF

def Proof (N L : ℕ) (b : ℝ) :=
  ∃ (f : ℕ → M) (P : M), (∀ n < L, Minorant8 N L n (f n)) ∧ Cone L P ∧
    ∀ F ⊆ range L, (∑ n ∈ range L, f n F) = b + P F

theorem Proof.sound (hp : Proof N L b) (hN : N ≤ L) {F : V}
    (hF : F ⊆ range L) (hc : ∀ n, sumRep (↑F : Set ℕ) n ≤ 8) :
    b ≤ ((range N).filter (fun n => sumRep (↑F : Set ℕ) n = 0)).card := by
  obtain ⟨f,P,hf,hP,he⟩ := hp
  have hh : (range L).filter (· < N) = range N := by ext; simp; omega
  calc
    _ ≤ b + P F := le_add_of_nonneg_right (hP.sound hc)
    _ = _ := (he _ hF).symm
    _ ≤ ∑ n ∈ range L, if n < N then Exposure.miss n F else 0 :=
      sum_le_sum fun n hn => (hf n (mem_range.mp hn)).2 _ ⟨hF,hc n⟩
    _ = _ := by rw [← sum_filter,hh]; unfold Exposure.miss; rw [sum_boole]

lemma Proof.dual (hc : Proof N L b) (hN : N ≤ L)
    (hp : Level L h ψ) :
    b ≤ ∑ n ∈ range N, h n := by
  obtain ⟨f,P,hf,hP,he⟩ := hc
  have hh : ψ (∑ n ∈ range L, f n) =
      ψ ((fun _ => b) + P) := by
    apply hp.respects
    intro F hF
    simpa only [Finset.sum_apply,Pi.add_apply] using he F hF
  rw [map_sum,map_add,hp.unit] at hh
  have ht : (range L).filter (· < N) = range N := by ext; simp; omega
  calc
    _ ≤ b + ψ P := le_add_of_nonneg_right (hp.positive hP)
    _ = _ := hh.symm
    _ ≤ ∑ n ∈ range L, if n < N then h n else 0 :=
      sum_le_sum fun n hn => hp.one (mem_range.mp hn) (hf n (mem_range.mp hn))
    _ = _ := by rw [← sum_filter,ht]

theorem no_level_four {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ L ≥ N, ∀ b, Proof N L b → b < η*N := by
  obtain ⟨_,h,hp,hs⟩ := feasible hη
  filter_upwards [hs] with N hn L hL b hb
  exact (hb.dual hL (hp L)).trans_lt hn

end Erdos749.Moment.Shield
