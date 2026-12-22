import Erdos749.ReedRider

/-! Each place is an actual finite field, with an ordinary cyclic chart.
Distinct degrees can be reserved before making any label choices. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {f g : Word} {B : Bed} {D h : ℕ}

def period (D : ℕ) := 2^D - 1

lemma period_pos (hh : 1 ≤ h) : 0 < period h :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < 2) (by omega))

theorem period_coprime (hh : Nat.Coprime D h) : (period D).Coprime (period h) := by
  rw [Nat.Coprime,period,period,Nat.pow_sub_one_gcd_pow_sub_one,hh.gcd_eq_one]
  decide

lemma field_safe {K : Type*} [Field K] {E : Word →+* K} (D : Station E f)
    (hf : Irreducible f) (hb : f ∈ B) : Safe E B := by
  intro p hp hx
  refine isUnit_iff_ne_zero.mpr fun he => hx ?_
  exact assoc_word (hf.associated_of_dvd hp ((D.kernel _).mp he)) ▸ hb

theorem field_chart (hf : Irreducible f) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (H : Place K f.natDegree),
      Station H.read f ∧ Nonempty (Dial K (period f.natDegree)) := by
  let _ : Fact (Irreducible f) := ⟨hf⟩
  let K := AdjoinRoot f
  let _ : Module.Finite Bit K := (AdjoinRoot.powerBasis hf.ne_zero).finite
  let _ : Finite K := Module.finite_of_finite Bit
  let _ : Fintype K := Fintype.ofFinite _
  have D : Station (AdjoinRoot.mk f) f := ⟨bit_unit (leadingCoeff_ne_zero.mpr hf.ne_zero),
    AdjoinRoot.mk_surjective,fun _ => AdjoinRoot.mk_eq_zero⟩
  exact ⟨K,inferInstance,inferInstance,⟨AdjoinRoot.mk f,D.small⟩,D,Dial.field D.volume⟩

theorem have_place (hd : 64 ≤ D) : ∃ f : Word, Irreducible f ∧ f.natDegree = D := by
  have hh := ore_rich (B:=∅) (by simp [Clean]) hd
  have h : 0 < #(ore ∅ D) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hh
    exact (by positivity : 0 < 1023 * 2^D).not_ge hh
  obtain ⟨f,hf⟩ := card_pos.mp h
  exact ⟨f,(mem_ore.mp hf).1,(mem_ore.mp hf).2.1⟩

theorem coprime_places (hf : Irreducible f) (hg : Irreducible g)
    (hne : f.natDegree ≠ g.natDegree) : IsCoprime f g :=
  hf.coprime_iff_not_dvd.mpr fun h =>
    hne (congrArg natDegree (assoc_word (hf.associated_of_dvd hg h)))

theorem clean_pair (hne : f.natDegree ≠ g.natDegree) : Clean {f,g} := by
  intro x hx y hy he
  simp at hx hy
  grind

end Erdos749.Reed
