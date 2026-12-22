import Erdos749.InletWindow

/-! A prime cycle putting the first fully supplied shell at a
prescribed absolute dyadic scale. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

lemma fit (hk : K ≤ 2^(104*scale e)) (hK : 0 < K) :
    ∃ k, k ≤ 52*scale e ∧ 2^(2*k) ≤ K ∧ K ≤ 2^(2*k+2) := by
  let k := Nat.log 2 K / 2
  have ha := Nat.log_mono_right (b:=2) hk
  rw [Nat.log_pow (by decide : 1 < (2:ℕ))] at ha
  exact ⟨k,by unfold k; omega,le_trans (Nat.pow_le_pow_right (by decide)
    (show 2*k ≤ Nat.log 2 K by unfold k; omega)) (Nat.pow_log_le_self _ hK.ne'),
    Power.relax (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) K).le (by unfold k; omega)⟩

lemma fresh (h : Window e s) (hk : K ≤ 2^(104*scale e)) (hK : 0 < K) :
    ∃ P m k, P.Prime ∧ Opening e s P K m k := by
  obtain ⟨k,hd,hl,hr⟩ := fit hk hK
  have hs := h.spacing
  obtain ⟨ha,hb⟩ := h.comfort
  let m := (s-2*k-8)/2
  have hm : 2*(m+k)+8 ≤ s ∧ s ≤ 2*(m+k)+9 := by unfold m; omega
  obtain ⟨P,hP,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (4^m) (by positivity)
  have hp : P ≤ 4^(m+1) := by rw [pow_succ]; omega
  refine ⟨P,m,k,hP,⟨by omega,h₁.le,hp,Power.relax hk (by omega),by omega,
    hl,hr,by unfold endAt; positivity,?_,by omega⟩,by omega,?_,?_,hm.2⟩
  · exact Power.mul (le_refl (2^1)) (le_refl (2^(s+span e))) (show
      1+(s+span e) ≤ 3*m by unfold span; omega)
  · rw [show (4:ℕ)=2^2 by decide,← pow_mul] at hp
    exact Power.mul (le_refl (2^4)) (Power.mul hp hr le_rfl) (by omega)
  · rw [show (4:ℕ)=2^2 by decide,← pow_mul] at h₁
    refine le_trans ?_ (Nat.mul_le_mul_left 512 (Nat.mul_le_mul h₁.le hl))
    rw [show (512:ℕ)=2^9 by decide,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Erdos749.Inlet
