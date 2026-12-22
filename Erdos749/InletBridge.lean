import Erdos749.InletAtlas

/-! A one-step interface theorem in terms of physical data, an
arbitrary earlier history and the high template's self price. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

variable {r s : ZMod P}

variable {F : ℕ → Finset (ZMod P)}
open Erdos749.Trellis
open Erdos749.Beacon Real
variable {b B : ℝ} {M : Finset (Finset (ZMod P))}

variable {C J : ℕ}

structure Tariff (m j c : ℕ) (X Y : Finset ℕ) (K : ℕ) (a : ZMod P × ZMod P)
    (F : ℕ → Finset (ZMod P)) (C w : ℕ) : Prop where
  cover : ∀ x y, Page.Covers (F x) (F y)
  cap : ∀ x y, Bound (F x) (F y) C
  history : ∀ t < w, ∀ i < 3, j * rate X Y K a F t i ≤ c*m

structure Clock (P K m k j w : ℕ) : Prop where
  start : 100000000 ≤ m
  prime_low : 4^m ≤ P
  prime_high : P ≤ 4^(m+1)
  menu : K ≤ 2^(m/14)
  thin : k+2*j ≤ m/5000
  many : 2^(2*k) ≤ K
  few : K ≤ 2^(2*k+2)
  room : 0 < w
  roof : w ≤ 2^(3*m)
  tilt : 1 ≤ j

def hold (m k j : ℕ) := 2^(m+k-4*j)

omit [Fact P.Prime] [NeZero K] in
lemma bounds (h : Clock P K m k j w) :
    hold m k j ≤ P ∧ 2*K^2 ≤ hold m k j ∧
    2*hold m k j ≤ K*2^(m-(k+2*j)) := by
  have hm := h.start
  have hh := h.thin
  have hj := h.tilt
  unfold hold
  refine ⟨le_trans ?_ h.prime_low,?_,?_⟩
  · rw [show (4:ℕ)=2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [sq]
    exact Reed.Power.mul (le_refl (2^1)) (Reed.Power.mul h.few h.few le_rfl) (by omega)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ h.many)
    rw [← pow_add]
    exact Reed.Power.mul (le_refl (2^1)) le_rfl (by omega)

omit [Fact P.Prime] [NeZero K] in
lemma stock (h : Clock P K m k j w) (hj : 6 ≤ j) (hX : ∀ t, sumRep (↑X) t ≤ 2^j)
    (t : ℕ) : #(board X P K t) ≤ 2^(k+j) := by
  have hh : 6*K+1 ≤ 2^(2*k+5) := by
    have hc : 0 < K := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h.many
    exact le_trans (by omega : 6*K+1 ≤ 8*K)
      (Reed.Power.mul (le_refl (2^3)) h.few (by omega))
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  rw [← pow_mul]
  exact (local_volume P K t hX).trans (Reed.Power.mul hh le_rfl (by omega))

theorem bridge (hs : Source C J b B) (hc : 10*(b+B) ≤ c)
    (h : Clock P K m k j w) (hj : 6 ≤ j)
    (hX : ∀ t, sumRep (↑X) t ≤ 2^j)
    (hy : ∀ y ∈ Y, y < P*K) (hh : #Y ≤ hold m k j) :
    ∃ (a : ZMod P × ZMod P) (F : ℕ → Finset (ZMod P)), Tariff m j c X Y K a F C w := by
  obtain ⟨hu,hk,ht⟩ := bounds h
  obtain ⟨a,ha⟩ := choose_atlas P K hy hh hu hk ht
  obtain ⟨Ω,_,_,f,g,hf,hg⟩ := hs.supply m P h.start h.prime_low h.prime_high _
    (sized ha h.menu (Nat.sub_le ..))
  obtain ⟨η,hη⟩ := enroll hg hs.bpos w X Y K a (inside Y a) (quote j) (quote_pos _)
  refine ⟨a,fun x => f (η x),fun x y => hf.cover _ _,fun x y => hf.cap _ _,?_⟩
  intro t ht i hi
  have hz := h.thin
  have hm := h.start
  exact rate_limit hs.bpos hs.Bpos hc h.room h.roof (by omega) (stock h hj hX t)
    (fun x => demand_le (ha _ (inside _ _ _)) hz (by omega)) (hη t ht i hi)

end Erdos749.Inlet
