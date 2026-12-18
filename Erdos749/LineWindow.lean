import Erdos749.LineBudget

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

/-!
Finite-window theorem for arbitrary rational affine maps, with no bound
on their coefficients. The sizes of the past sets, not their sumset
caps, are used. M can be any upper envelope above the square-root scale.
-/

structure Schedule (Z : ℕ → Finset ℕ) (R : ℕ) (θ δ M : ℝ)
    (N n r : ℕ) : Prop where
  length : r ≤ n
  square : √(N:ℝ) ≤ M
  past : ∀ j, 0 < j → j ≤ r → Z (n-j) ⊆ range N ∧ ((Z (n-j)).card:ℝ)*θ^j ≤ M
  steps : ∀ j, n-r ≤ j → j < n → Cover Z R (δ*M) j

lemma Schedule.shorten {δ δ' : ℝ} {r' : ℕ} (h : Schedule Z R θ δ M N n r)
    (hr : r' ≤ r) (hd : δ ≤ δ') : Schedule Z R θ δ' M N n r' where
  length := hr.trans h.length
  square := h.square
  past j hj h' := h.past j hj (h'.trans hr)
  steps j hj h' := (h.steps j (by omega) h').mono
    (mul_le_mul_of_nonneg_right hd ((sqrt_nonneg _).trans h.square))

lemma Schedule.compress (hh : Horizon R k θ ε u r) (he : 0 < ε)
    (hs : Schedule Z R θ (ε/((R:ℝ)+1)^r) M N n r)
    (hN : 2^(u*r) ≤ N) (hf : F ⊆ Z n) (hx : F ⊆ range N) (hc : Cap F k) :
    ∃ (S T : Finset ℚ) (K : Finset ℕ),
      (S.card:ℝ) ≤ ε*M ∧ T.card ≤ R^r ∧ (K.card:ℝ) ≤ 2*(ε*M) ∧
      ∀ x ∈ F, x ∈ K ∨ ∃ s ∈ S, ∃ t ∈ T, (x:ℚ) = s+t := by
  have hm := (sqrt_nonneg _).trans hs.square
  have hp := hs.length
  obtain ⟨U,J,W,hu,hj,hw,hy,hc'⟩ := line_chain
    (show 0 ≤ ε/((R:ℝ)+1)^r*M by positivity)
    (fun j hj hj' => hs.steps j hj (show j < n from hj'.trans_le (Nat.sub_add_cancel hp).le))
  rw [Nat.sub_add_cancel hp] at hc'
  obtain ⟨h₁,h₂⟩ := hs.past r hh.time le_rfl
  refine compress_lines hh he hx h₁ hc hN hs.square h₂ hu ?_ hw hy (fun x h => hc' x (hf h))
  exact hj.trans_eq (by field_simp)

lemma cap_step {S T : Finset ℚ} {J : Finset ℕ}
    (h : ∀ x ∈ F, x ∈ J ∨ ∃ a ∈ S, ∃ t ∈ T, (x:ℚ) = a+t)
    (hc : Cap F (k+1)) (he : 0 < ε) (hm : 0 ≤ M) (hs : (S.card:ℝ) ≤ ε/4*M)
    (hu : T.card ≤ H) (hj : (J.card:ℝ) ≤ 2*(ε/4*M))
    (hB : ∀ G ⊆ F, Cap G k → (G.card:ℝ) ≤ ε/(4*(2*(H:ℝ)^2+1))*M) :
    (F.card:ℝ) ≤ ε*M := by
  let e := ε/(4*(2*(H:ℝ)^2+1))
  have hg : 2*(T.card:ℝ)^2*(e*M) ≤ ε/4*M := by
    calc
      _ ≤ (2*(H:ℝ)^2+1)*(e*M) := by
        apply mul_le_mul_of_nonneg_right _ (by unfold e; positivity)
        exact (show 2*(T.card:ℝ)^2 ≤ 2*(H:ℝ)^2 by gcongr).trans (by linarith)
      _ = _ := by unfold e; field_simp
  have hh := rational_budget h hc hB (by positivity)
  unfold e at hg
  linarith only [hh,hs,hj,hg]

theorem finite_affine (R k : ℕ) (ht : 1 < θ) (he : 0 < ε) :
    ∃ (N₀ r : ℕ) (δ : ℝ), 0 < r ∧ 0 < δ ∧
      ∀ {Z : ℕ → Finset ℕ} {N n : ℕ} {M : ℝ}, N₀ ≤ N →
        Schedule Z R θ δ M N n r →
          ∀ F ⊆ Z n, F ⊆ range N → Cap F k → (F.card:ℝ) ≤ ε*M := by
  induction k generalizing ε with
  | zero =>
    refine ⟨⌈(1/ε)^2⌉₊,1,1,by norm_num,by norm_num,?_⟩
    intro Z N n M hN hw F _ _ hc
    have hu : 1/ε ≤ M := by
      refine LE.le.trans ?_ hw.square
      exact le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hN))
    rw [mul_comm]
    exact (show (F.card:ℝ) ≤ 1 by exact_mod_cast cap_one hc).trans ((div_le_iff₀ he).mp hu)
  | succ k ih =>
    obtain ⟨u,r,hh⟩ := choose_horizon R (k+1) ht (show 0 < ε/4 by positivity)
    let T := R^r
    obtain ⟨N₀,l,d,hl,hd,hi⟩ := ih (show 0 < ε/(4*(2*(T:ℝ)^2+1)) by positivity)
    let e := ε/4/((R:ℝ)+1)^r
    have he' : 0 < e := by unfold e; positivity
    refine ⟨max N₀ (2^(u*r)),max l r,min d e,by omega,lt_min hd he',?_⟩
    intro Z N n M hN hw F hf hx hc
    have hm := (sqrt_nonneg _).trans hw.square
    have h₁ := hw.shorten (le_max_right l r) (min_le_right d e)
    have h₂ := hw.shorten (le_max_left l r) (min_le_left d e)
    obtain ⟨S,T',J,hs,hu,hj,hy⟩ := h₁.compress hh (by positivity)
      ((le_max_right _ _).trans hN) hf hx hc
    refine cap_step hy hc he hm hs hu hj ?_
    intro G hg hg'
    exact hi ((le_max_left _ _).trans hN) h₂ G (hg.trans hf) (hg.trans hx) hg'

end Erdos749.Affine
