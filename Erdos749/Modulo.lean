import Erdos749.LowDigit

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets.Lift

variable {p : ℕ} [Fact p.Prime]

/-!
Use representatives n + 2p² = c + 2p d with p ≤ c < 3p.
The two +p switches repair the low carry. The high carry needs
at most a single unit of the outer digit.
-/

lemma recover_gap {a b k : ℕ} (h : (a:ZMod p) = b) (ha : a < b+p)
    (hb : b < (k+1)*p) :
    ∃ i ≤ k, a+p*i = b := by
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  have ht : a ≤ b := by
    by_contra! h'
    have hh := Nat.le_of_dvd (by omega : 0 < a-b)
      ((Nat.modEq_iff_dvd' h'.le).mp he.symm)
    omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' ht).mp he
  refine ⟨i,?_,by omega⟩
  apply Nat.le_of_lt_succ
  apply lt_of_mul_lt_mul_left (a := p)
  rw [← hi,mul_comm p,Nat.succ_eq_add_one]
  omega
  exact Nat.zero_le _

lemma digit_decompose {r : ℕ} (hr : r < modulus p) :
    ∃ c d : ℕ, p ≤ c ∧ c < 3*p ∧ p ≤ d+1 ∧ d < 2*p ∧
      c + 2*p*d = r + modulus p := by
  let t := r + modulus p - p
  have hp := prime_pos (p := p)
  have he : t+p = r + modulus p := by
    have := le_mod (p := p)
    unfold t
    omega
  let d := t / (2*p)
  let c := t % (2*p) + p
  have hc : p ≤ c ∧ c < 3*p := by
    have := Nat.mod_lt t (by omega : 0 < 2*p)
    unfold c
    omega
  have hh : c + 2*p*d = r + modulus p := by
    unfold c d
    linarith only [he,Nat.mod_add_div t (2*p)]
  refine ⟨c,d,hc.1,hc.2,?_,?_,hh⟩
  · by_contra! h
    have hl := Nat.mul_le_mul_left (2*p) (show d+2 ≤ p by omega)
    unfold modulus at hh
    nlinarith
  · by_contra! h
    have hl := Nat.mul_le_mul_left (2*p) h
    unfold modulus at hh hr
    nlinarith

theorem digit_covers (L : Slopes p) {r : ℕ} (hr : r < modulus p) :
    r ∈ support (digit L) ∨ r + modulus p ∈ support (digit L) := by
  obtain ⟨c,d,hc,hc',hd,hd',he⟩ := digit_decompose hr
  obtain ⟨a,ha,b,hb,u,v,hu,hv⟩ := L.cover d c
  have hu' : ((u.val + v.val:ℕ):ZMod p) = d := by simpa using hu
  have hv' : (((a*u^2).val + (b*v^2).val:ℕ):ZMod p) = c := by simpa using hv
  obtain ⟨i,hi,h₁⟩ := recover_gap (k := 2) hv'
    (by have := (a*u^2).val_lt; have := (b*v^2).val_lt; omega) (by omega)
  obtain ⟨j,hj,h₂⟩ := recover_gap (k := 1) hu'
    (by have := u.val_lt; have := v.val_lt; omega) (by omega)
  obtain ⟨x,y,hx,hy,hxy⟩ : ∃ x y : ℕ, x ≤ 1 ∧ y ≤ 1 ∧ x+y=i :=
    ⟨min i 1,i-1,by omega,by omega,by omega⟩
  have h₃ : enc a u + p*x ∈ digit L :=
    mem_biUnion.mpr ⟨a,ha,mem_doubled.mpr ⟨u,x,hx,rfl⟩⟩
  have h₄ : enc b v + p*y ∈ digit L :=
    mem_biUnion.mpr ⟨b,hb,mem_doubled.mpr ⟨v,y,hy,rfl⟩⟩
  have h₅ : enc a u + p*x + (enc b v + p*y) + modulus p * j = r + modulus p := by
    rw [← he,← h₁,← h₂,← hxy]
    unfold enc modulus
    ring
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl
  · exact Or.inr (mem_support.mpr ⟨_,h₃,_,h₄,by simpa using h₅⟩)
  · exact Or.inl (mem_support.mpr ⟨_,h₃,_,h₄,by simpa using h₅⟩)

end Erdos749.Packets.Lift
