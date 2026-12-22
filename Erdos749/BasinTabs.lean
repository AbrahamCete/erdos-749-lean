import Erdos749.BasinMargin

/-! Any template with an appropriate sliding-window estimate can be
used at the same interface. The old and new ranges may overlap. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

def quiet (X : Finset ℕ) (K P k e s : ℕ) :=
  ∀ t < 2*endAt s e, 2^(s+64*amp e) ≤ t →
    #(board X P K t)*2^(amp e) ≤ 2^k

lemma reserve_low (h : Window e s) (o : Opening e s P K m k) (hK : 2^scale e ≤ K)
    (hx : ∀ t, sumRep (↑X) t ≤ arcCap e) (t : ℕ) :
    #(board X P K t) * 2^(mild e) ≤ m * 2^(discount k e) := by
  obtain ⟨hl,hm⟩ := setup h o hK
  refine le_trans ?_ (Nat.mul_le_mul_right _ hm)
  unfold scale discount mild
  rw [← pow_add]
  have hh : 6*K+1 ≤ 2^(2*k+5) := by
    have hc : 0 < K := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hK
    exact le_trans (by omega : 6*K+1 ≤ 8*K)
      (Power.mul (le_refl (2^3)) o.clock.few (by omega))
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul]
  have := h.start
  exact Power.mul ((local_volume P K t hx).trans
    (Power.mul hh (le_refl (2^(1001*e+e/2))) le_rfl)) le_rfl (by omega)

lemma variable_duty (h : Window e s) (o : Opening e s P K m k) (hK : 2^scale e ≤ K)
    (hx : ∀ t, sumRep (↑X) t ≤ arcCap e) (hq : quiet X K P k e s)
    (t : ℕ) (ht : t < 2*endAt s e) :
    #(board X P K t) * 2^(duty e s t) ≤ m * 2^(discount k e) := by
  unfold duty
  split
  · next ht' =>
      obtain ⟨_,hm⟩ := setup h o hK
      refine (hq t ht ht').trans (le_trans ?_ (Nat.mul_le_mul_right _ hm))
      have := h.start
      unfold scale discount
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact reserve_low h o hK hx t

variable [Fact P.Prime] [NeZero K] {b B : ℝ}

lemma choose (hs : Beacon.Source C J b B) (hc : 10*(b+B) ≤ c)
    (h : Window e s) (o : Opening e s P K m k) (hK : 2^scale e ≤ K)
    (hx : ∀ t, sumRep (↑X) t ≤ arcCap e) (hq : quiet X K P k e s)
    (hy : ∀ y ∈ Y, y < 2^s) (hn : ∀ t, sumRep (↑Y) t ≤ scale e) :
    ∃ (a : ZMod P × ZMod P) (F : ℕ → Finset (ZMod P)),
      Invoice m c X (rolled Y (P*K)) K a F C (2*endAt s e) (duty e s) := by
  obtain ⟨hu,hk,ht⟩ := stores h o hK
  exact arrange hs hc o.clock (rolled_bound (Nat.mul_pos (pos _) (NeZero.pos _)))
    (concentrated hy hn o) hu hk ht (Nat.sub_le ..) _ (variable_duty h o hK hx hq)

end Erdos749.Basin
