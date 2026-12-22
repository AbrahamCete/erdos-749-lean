import Erdos749.SoundColour

/-! Rotations are chosen once per pair of low words, not once per
earlier level. Positive lifts localize the possible interval of the
larger letter. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}
variable {S : WordSet I} {C : Finset (Chart I)} {U : Finset (Strip I)}

variable {b₁ b₂ z z' p q f g : ℕ}

lemma align (hb : b₁ < m) (ht : turn m z b₁ + q = t) :
    ∃ r < 67, b₁ + r*m = turn m z (t%m) + q ∨ 65*m ≤ q := by
  by_cases hh : 65*m ≤ q
  · exact ⟨0,by decide,Or.inr hh⟩
  have hm := Nat.zero_lt_of_lt hb
  have hz : b₁ ≡ turn m z (t%m) + q [MOD m] := by
    refine Nat.ModEq.add_left_cancel' (turn m z b₁) ((turn_eq hb z).trans ?_)
    rw [add_left_comm,ht]
    exact ((Nat.ModEq.refl _).add (Nat.mod_modEq t m).symm).trans
      (turn_eq (Nat.mod_lt _ hm) z) |>.symm
  have he := Nat.mod_add_div (turn m z (t%m) + q) m
  rw [← hz,Nat.mod_eq_of_lt hb,mul_comm m] at he
  refine ⟨_,?_,Or.inl he⟩
  apply (Nat.div_lt_iff_lt_mul hm).mpr
  have := turn_lt hm z (t%m)
  omega

lemma lift_align (hb : b₁ < m) (hh : 2^v ≤ m)
    (ht : turn m z b₁ + (turn (2^v) z' b₂ + p*2^v) = t) (hp : p ≤ 64) :
    ∃ r < 67, b₁ + r*m = turn m z (t%m) + (turn (2^v) z' b₂ + p*2^v) := by
  obtain ⟨r,hr,he|he⟩ := align hb ht
  · exact ⟨r,hr,he⟩
  · have := turn_lt (Nat.two_pow_pos v) z' b₂
    have := Nat.mul_le_mul_right (2^v) hp
    omega

lemma quotient_small (hb : b₁ < m) (hz : z < m) :
    ∃ k < 2, turn m z b₁ + b₁ = z + k*m := by
  have hh := Nat.mod_add_div (turn m z b₁+b₁) m
  have ht := turn_eq hb z
  rw [ht,Nat.mod_eq_of_lt hz,mul_comm m] at hh
  refine ⟨_,?_,hh.symm⟩
  have := turn_lt (Nat.zero_lt_of_lt hb) z b₁
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

lemma turn_lift (hb : b₁ < span h u) (hz : z < 2^h-1) (hu : u ≤ h) :
    ∃ k < 2, turn (span h u) z b₁ + b₁ ≡ z + k*(2^h-1) [MOD 2^u] := by
  rcases hu.eq_or_lt with rfl|hu
  · rw [span_full] at hb ⊢
    obtain ⟨k,hk,he⟩ := quotient_small hb hz
    exact ⟨k,hk,he ▸ Nat.ModEq.refl _⟩
  · rw [span_partial hu] at hb ⊢
    exact ⟨0,by decide,by simpa only [zero_mul,add_zero] using turn_eq hb z⟩

lemma prescribed (hu : u ≤ h) (hv : v ≤ u) (hb : b₁ < span h u) (hy : b₂ < 2^v)
    (hz : z < 2^h-1) (hz' : z' < 2^h-1) (hf : z+z' ≡ f [MOD 2^h-1])
    (hf' : f < 2^h-1)
    (ht : turn (span h u) z b₁ + (turn (2^v) z' b₂ + p*2^v) = t) :
    ∃ k < 3, b₁ + b₂ + t ≡ f + k*(2^h-1) [MOD 2^v] := by
  obtain ⟨k,hk,he⟩ := turn_lift hb hz hu
  let c := (z+z') / (2^h-1)
  have hc : z+z' = f + c*(2^h-1) := by
    have hh := Nat.mod_add_div (z+z') (2^h-1)
    rw [hf,Nat.mod_eq_of_lt hf',mul_comm (2^h-1)] at hh
    exact hh.symm
  have h₀ : c<2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  refine ⟨c+k,by omega,?_⟩
  have hx := (he.of_dvd (pow_dvd_pow _ hv)).add (turn_eq hy z')
  have hh := hx.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (2^v) p))
  rw [add_zero,add_right_comm z, hc,add_assoc f,← add_mul] at hh
  rw [← ht]
  convert hh using 1
  ring

end Erdos749.Sound
