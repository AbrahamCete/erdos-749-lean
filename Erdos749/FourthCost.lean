import Erdos749.FourthThreshold

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Fourth

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! Sharp fourth-root minimax. The host cap is four in both directions. -/

def reach (d t : ℕ) := (t^4)^(8 * budget d t)

def test (D : Set ℕ) (d t : ℕ) :=
  ∀ T ⊆ range (t^4), (∀ n, ways T T n ≤ 3) → t^2 ≤ d*T.card →
    ∀ B : Set ℕ, ∀ u : ℕ, (∀ x ∈ T, u+x ∈ B) →
    ∃ n : ℕ, u+t^4 ≤ n ∧ n < u+reach d t ∧ t < 512*d^2*mixed D B n

lemma test.mono (ht : test D d t) (hd : D ⊆ A) : test A d t := by
  intro T hs hc hh B u hu
  obtain ⟨n,h₁,h₂,h₃⟩ := ht T hs hc hh B u hu
  refine ⟨n,h₁,h₂,h₃.trans_le (Nat.mul_le_mul_left _ (ways_mono ?_ Subset.rfl _))⟩
  intro x hx
  exact mem_box.mpr ⟨(mem_box.mp hx).1,hd (mem_box.mp hx).2⟩

theorem frozen (hd : 0 < d) (ht : 1024*d^2 ≤ t) (hf : F ⊆ range (d*t))
    (hc : 4 ≤ c) (hu : ∀ n, ways F F n ≤ c) :
    ∃ G : Finset ℕ, G ⊆ range (reach d t) ∧ G ∩ range (d*t) = F ∧
      (∀ n, ways G G n ≤ c) ∧ test G d t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ready hd ht
  obtain ⟨V,hv,hm,hb⟩ := Flag.alphabet 0 h₄
  have hp : 0 < modulus d t := by unfold modulus Flag.radix Flag.root; positivity
  obtain ⟨G,hs,hh,hG,hg⟩ := Flag.install hv hp h₁ h₂ h₃ hf hc hu
  refine ⟨G,hs,hh,hG,?_⟩
  intro T hs hc hh B u hB
  obtain ⟨U,hU,h'⟩ := extract hv hm hb hd ht hs hc hh
  obtain ⟨n,hl,hr,hn⟩ := hg U hU B u (fun x hx => hB x (h' hx))
  exact ⟨n,hl,hr,by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 512*d^2)).mp hn⟩

/-- All sufficiently large fourth-power widths. The upper bound
holds against every infinite host and for all target sums at once.
The lower bound uses one finite host against all responding sets. -/
theorem sharp (ht : 1024*16^2 ≤ t) :
    (∀ D : Set ℕ, (∀ n, sumRep D n ≤ 4) →
      ∃ B : Finset ℕ, B ⊆ range (t^4) ∧ t^2 ≤ 16*B.card ∧
        (∀ n, ways B B n ≤ 2) ∧ ∀ n, mixed D B n ≤ t) ∧
    (∃ G : Finset ℕ, G ⊆ range (reach 16 t) ∧ (∀ n, ways G G n ≤ 4) ∧
      ∀ B ⊆ range (t^4), t^2 ≤ 16*B.card → (∀ n, ways B B n ≤ 3) →
        ∃ n : ℕ, t^4 ≤ n ∧ n < reach 16 t ∧ t < 131072 * mixed G B n) := by
  refine ⟨fun _ h => upper (by norm_num at ht; omega) h,?_⟩
  obtain ⟨G,hs,_,hg,h⟩ := frozen (by decide : 0 < 16) ht (empty_subset _) (le_refl 4)
    (by simp [ways,solutions])
  refine ⟨G,hs,hg,fun B hb ht hc => ?_⟩
  simpa only [zero_add,show 512*16^2=131072 by decide] using h B hb hc ht B 0 (fun _ hx => by rwa [zero_add])

end Erdos749.Trap.Fourth
