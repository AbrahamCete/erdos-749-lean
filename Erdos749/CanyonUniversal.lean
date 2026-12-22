import Erdos749.CanyonQuiverCost

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

variable {C J : ℕ}

def Prepared (P C J n k d : ℕ) :=
  ∃ (Ω : Type) (F : Ω → Finset (ZMod P)) (g : Bool → Ω → Finset (ZMod P)),
    Beacon.Mark F g P (C^n) (J^n) ∧
    ∀ A : Finset (Finset ℕ), A.card ≤ P^k →
      (∀ Y ∈ A, Resident (2*((n-3)*d)) (2^(d/2)) Y) →
      ∃ w, ∀ Y ∈ A, Calm P (points (F w)) Y (16*(k+1)*n+1)

lemma deployment (S : Stock ((16^d)^n) C J d n) (hn : 4 ≤ n) (hd : 1 ≤ d)
    (hl : (3*C+1)*n+l ≤ d)
    (he : (2^(d/2)+1:ℝ)*share k n d ≤ 2^l) :
    Prepared ((16^d)^n) C J n k d := by
  refine ⟨S.F.Code,fun v => S.F.patch v (),S.g,S.marked,?_⟩
  intro A hA hy
  have hh : log ((Fintype.card A:ℝ) * Fintype.card Unit * (↑((16^d)^n:ℕ) : ℝ)) ≤ share k n d := by
    rw [Fintype.card_coe]
    push_cast
    exact (share_log _ hA).trans_eq (by unfold share;push_cast;ring)
  have he' : ((↑(2^(d/2):ℕ):ℝ)+1)*share k n d ≤ 2^l := by push_cast;exact he
  obtain ⟨v,hv⟩ := S.F.clearance (k:=3*C+1) (fun i : A => i.1) (fun _ => (n-3)*d)
    (fun i => hy _ i.2) hh (by exact_mod_cast share_pos hn hd k) Nat.lt_two_pow_self.le he'
  have hu : (n-3)*d + 2*d + 2*S.F.lost + (3*C+1)*S.F.turns + l ≤ S.F.width := by
    rw [S.exact_lost,S.exact_turns,S.total,Nat.sub_mul]
    have := Nat.mul_le_mul_right d (by omega : 3 ≤ n)
    omega
  have ht : ⌈4*(share k n d:ℝ)/d⌉₊ ≤ 16*(k+1)*n := by
    rw [Nat.ceil_le,div_le_iff₀ (by positivity)]
    unfold share
    push_cast
    exact le_of_eq (by ring)
  exact ⟨v,fun Y hY => (hv ⟨Y,hY⟩ hu ()).weaken (Nat.succ_le_succ ht)⟩

/-- A marked, complete, bounded-cap deck independent of the adversary menu.
Once a menu of **arbitrary polynomial size** is supplied, choose a code
with simultaneous constant mixed cost against all its shorter residents. -/
theorem universal :
    ∃ C J : ℕ, 0 < C ∧ 0 < J ∧ ∀ n : ℕ, 4 ≤ n → ∀ k : ℕ,
      ∀ᶠ d : ℕ in atTop, Prepared ((16^d)^n) C J n k d := by
  obtain ⟨C,J,b,B,h⟩ := Beacon.supply
  refine ⟨C,J,h.cpos,h.jpos,fun n hn k => ?_⟩
  filter_upwards [eventually_ge_atTop (100000000+6*C),quota C n k] with d hd hq
  have hw : Window C d d := ⟨by omega,(le_trans (by omega : 6*C ≤ d)
    Nat.lt_two_pow_self.le),le_rfl⟩
  obtain ⟨S⟩ := stockpile h hw (by omega) n
  obtain ⟨l,hl,he⟩ := hq
  exact deployment S hn hw.pos hl he

end Erdos749.Canyon
