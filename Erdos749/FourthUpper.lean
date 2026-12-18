import Erdos749.FourthChoice

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Fourth

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

open Lift

lemma exists_seed {p : ℕ} [Fact p.Prime] (hp : 7 < p) :
    ∃ V : Finset ℕ, seed V (2*p^2+1) p ∧ V.card = p := by
  obtain ⟨S⟩ := slopes_exist hp
  obtain ⟨a,ha,_⟩ := S.cover 0 0
  refine ⟨scatter a 0,⟨?_,?_,ways_translates (trace_bound (S.regular a ha a ha)) _ _⟩,
    scatter_card _ _⟩
  · intro x hx
    have := (scatter_range a hx).2
    exact mem_range.mpr (by omega)
  · intro x hx y hy
    exact Flag.scatter_gap a hx hy

lemma sample (ht : 8 ≤ t) (hc : ∀ n, sumRep D n ≤ c) (hb : c*t^2 ≤ 4*k*(k+1)) :
    ∃ F : Finset ℕ, seed F (t^4/8+1) (t^2/8) ∧ t^2 < 16*F.card ∧ compatible D F k := by
  have ht' : 64 ≤ t^2 := by nlinarith
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (t^2/8) (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨V,hv,he⟩ := exists_seed (by omega : 7 < p)
  have hk : V.card*c ≤ k*(k+1) := by
    have := Nat.mul_le_mul_left c (show 4*p ≤ t^2 by omega)
    rw [he]
    nlinarith only [this,hb]
  obtain ⟨F,hf,hs,hh⟩ := choice hc hv hk
  have hh' : 2*p^2 ≤ t^4/8 := by
    have := Nat.pow_le_pow_left (by omega : 4*p ≤ t^2) 2
    rw [mul_pow,← pow_mul] at this
    norm_num at this
    omega
  exact ⟨F,⟨hf.loc.trans (range_mono (by omega)),fun x hx y hy h =>
    (Nat.add_le_add_left h₁.le x).trans (hf.gap x hx y hy h),hf.sidon⟩,by omega,hh⟩

theorem upper (ht : 8 ≤ t) (hc : ∀ n, sumRep D n ≤ 4) :
    ∃ F : Finset ℕ, F ⊆ range (t^4) ∧ t^2 ≤ 16*F.card ∧
      (∀ n, ways F F n ≤ 2) ∧ compatible D F t := by
  obtain ⟨F,hf,hs,hh⟩ := sample (k := t) ht hc (by nlinarith)
  have hh' := Nat.pow_le_pow_left ht 4
  exact ⟨F,hf.loc.trans (range_mono (by norm_num at hh'; omega)),hs.le,hf.sidon,hh⟩

end Erdos749.Trap.Fourth
