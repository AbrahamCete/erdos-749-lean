import Erdos749.DigitMass
import Erdos749.ProjectionDensity

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

open Erdos749.Width
variable {A : Set ℕ} {C : ℝ} {m i j n : ℕ}

/-!
Choose a different modulus, not necessarily even a power, at every
cut. The frame bound only charges the number of possible differences;
there is no nesting hypothesis.
-/

def band (m i q : ℕ) := (small (m-i)).image (fun z => z*(q:ℤ))

lemma band_size (m i q : ℕ) : (band m i q).card ≤ 2*4^(m-i) :=
  card_image_le.trans (small_size _)

lemma in_band (hi : i ≤ m) (hq : 4^i ≤ q) (hF : F ⊆ range (4^m))
    {p : Pair} (hp : p ∈ pairs F) (h : p.1%q = p.2%q) :
    gap p ∈ band m i q := by
  have hh : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hu (x : ℕ) (hx : x ∈ F) : x / q < 4^(m-i) := by
    rw [Nat.div_lt_iff_lt_mul hh]
    refine (mem_range.mp (hF hx)).trans_le ?_
    exact (show 4^m = 4^(m-i)*4^i by rw [← pow_add,Nat.sub_add_cancel hi]).trans_le
      (Nat.mul_le_mul_left _ hq)
  have h₁ := hu _ (mem_product.mp hp).1
  have h₂ := hu _ (mem_product.mp hp).2
  refine mem_image.mpr ⟨(↑(p.1 / q):ℤ) - ↑(p.2 / q), ?_, ?_⟩
  · rw [small,mem_Ico,show (4:ℤ)^(m-i) = ((4^(m-i):ℕ):ℤ) by push_cast; rfl]
    have hsmall : ∀ a b c : ℕ, a < c → b < c → (-(c:ℤ) ≤ (a:ℤ) - b ∧ (a:ℤ)-b < c) :=
      fun _ _ _ _ _ => by omega
    exact hsmall _ _ _ h₁ h₂
  · rw [sub_mul,mul_comm (↑(p.1 / q):ℤ),mul_comm (↑(p.2 / q):ℤ),gap]
    have ha := Nat.mod_add_div p.1 q
    have hb := Nat.mod_add_div p.2 q
    rw [h] at ha
    have := congrArg (Nat.cast : ℕ → ℤ) ha
    have := congrArg (Nat.cast : ℕ → ℤ) hb
    push_cast at *
    omega

theorem band_frame {P : ℕ → Finset ℕ} {Q : ℕ → ℕ} (hF : F ⊆ range (4^m))
    (hP : ∀ i ≤ m, P i ⊆ F) (hQ : ∀ i ≤ m, 4^i ≤ Q i) :
    ∑ i ∈ range (m+1), (same (P i) (· % Q i) / 2^(m-i))^2 ≤ 6 * addEnergy F := by
  let B := fun i => band m (m-i) (Q (m-i))
  have hs : ∀ i ∈ range (m+1), (B i).card ≤ 2*4^i := by
    intro i hi
    have hl := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact (band_size _ _ _).trans_eq (by rw [Nat.sub_sub_self hl])
  have hh := frame (diffs F) (m := m+1) (B := B) (D := delta F)
    hs (fun d _ => delta_nn _ d)
  rw [← sum_range_reflect,Nat.add_sub_cancel] at hh
  refine LE.le.trans ?_ hh
  refine sum_le_sum fun i hi => pow_le_pow_left₀
    (div_nonneg (same_nn _ _) (by positivity)) ?_ _
  have hx := Nat.lt_succ_iff.mp (mem_range.mp hi)
  refine same_le_test (hP i hx) ?_
  intro p hp he
  rw [show B (m-i) = band m i (Q i) by unfold B; rw [Nat.sub_sub_self hx]]
  exact in_band hx (hQ i hx) ((hP i hx).trans hF) hp he

end Erdos749.Projection
