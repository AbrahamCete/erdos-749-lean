import Erdos749.GeometricRates

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

variable {σ β B : ℝ} {d : ℕ}

/-!
If all previous levels obey an exponential envelope, subsets of the
last level with any fixed cap must obey a strictly smaller envelope.
-/

structure History (Z : ℕ → Finset ℕ) (p R : ℕ) (B θ : ℝ) (n : ℕ) : Prop where
  bound : 1 ≤ B
  range : ∀ i ≤ n, Z i ⊆ Finset.range (p^n)
  past : ∀ i < n, ((Z i).card:ℝ) ≤ B*θ^i
  error : ∀ i < n, Cover Z R B i

lemma common_error (hb : 1 ≤ B) (hβ : 1 ≤ β) {J : Finset ℕ}
    (hj : (J.card:ℝ) ≤ ((R:ℝ)+1)^r * B) :
    2*((R:ℝ)^r)^2*(B*β^n) + (J.card+(R:ℝ)^r) ≤ 4*((((R:ℝ)+1)^r)^2*(B*β^n)) := by
  have hb' : 0 < B := by linarith
  have hβ' : 0 < β := by linarith
  have h₁ := one_le_pow₀ (show 1 ≤ (R:ℝ)+1 by simp) (n := r)
  have h₂ : (R:ℝ)^r ≤ ((R:ℝ)+1)^r :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₃ : B ≤ B*β^n := le_mul_of_one_le_right hb'.le (one_le_pow₀ hβ)
  have h₄ : ((R:ℝ)+1)^r ≤ (((R:ℝ)+1)^r)^2 := by nlinarith
  have h₅ := hj.trans (mul_le_mul h₄ h₃ hb'.le (sq_nonneg _))
  have h₆ := h₂.trans (h₄.trans (le_mul_of_one_le_right (sq_nonneg _) (hb.trans h₃)))
  have h₇ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ 2)
    (show 0 ≤ B*β^n by positivity)
  linarith only [h₅,h₆,h₇]

lemma path_reduction (h : History Z p R B θ n) (hr : 0 < r) (hn : r ≤ n)
    (ht : admissible R u r σ) (hp : p^n ≤ 2^(u*r)) (hβ : 1 ≤ β)
    (hf : F ⊆ Z n) (hc : Cap F (k+1))
    (hB : ∀ G ⊆ F, Cap G k → (G.card:ℝ) ≤ B*β^n) (hs : 1 < σ) :
    (F.card:ℝ) ≤ σ^r*(B*θ^(n-r)) + 4*((((R:ℝ)+1)^r)^2*(B*β^n)) := by
  have hb := h.bound
  have hb₀ : 0 ≤ B := by linarith
  have hβ₀ : 0 ≤ β := by linarith
  have hs₀ : 0 ≤ σ := by linarith
  obtain ⟨U,J,W,hu,hj,hw,hm,hy⟩ := line_chain hb₀
    (n := n-r) (r := r) (fun j _ hj => h.error j (by omega))
  rw [Nat.sub_add_cancel hn] at hy
  have hx := (h.range (n-r) (by omega)).trans (range_mono hp)
  have he := (hf.trans (h.range n le_rfl)).trans (range_mono hp)
  have hh := path_estimate ht he hx hu hw hm (fun x hx => hy x (hf hx)) hc hB (by positivity)
  rw [add_assoc] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (h.past (n-r) (by omega))
    (by positivity)) (common_error hb hβ hj))

lemma combine_rates (hb : 1 ≤ B) (hs : 1 < σ) (hst : σ^2 = θ) (hr : r ≤ n)
    (hgap : (((R:ℝ)+1)^r)^2*β^n*σ^r ≤ θ^n) {η : ℝ}
    (hη : 5*θ^n ≤ η^n*σ^r) :
    σ^r*(B*θ^(n-r)) + 4*((((R:ℝ)+1)^r)^2*(B*β^n)) ≤ B*η^n := by
  have hs₀ : 0 < σ := by linarith
  have hb₀ : 0 ≤ B := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos hs₀ r)
  have h₁ : σ^r*(B*θ^(n-r))*σ^r = B*θ^n := by
    calc
      _ = B*(θ^(n-r)*(σ^r)^2) := by ring
      _ = B*θ^n := by
        rw [← pow_mul,mul_comm r,pow_mul,hst,← pow_add,Nat.sub_add_cancel hr]
  have h₂ := mul_le_mul_of_nonneg_left hgap hb₀
  have h₃ := mul_le_mul_of_nonneg_left hη hb₀
  linarith only [h₁,h₂,h₃]

lemma choose_height (p d : ℕ) :
    ∃ u, ∀ n ≥ d, 0 < d → p^n ≤ 2^(u*(n/d)) := by
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (p^(2*d)) (by decide : 1 < 2)
  refine ⟨u,?_⟩
  intro n hn hd
  by_cases hp : p = 0
  · simp [hp,zero_pow (by omega : n ≠ 0)]
  have he := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (div_bounds hd hn).2.2
  rw [pow_mul] at he
  rw [pow_mul]
  exact he.trans (Nat.pow_le_pow_left hu.le _)

end Erdos749.Affine
