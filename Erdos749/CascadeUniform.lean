import Erdos749.CascadePool
import Erdos749.CascadeMoment
import Erdos749.CascadeRisk

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! A simultaneous maximum over all full-pool links, not just
a typical fibre. We can choose the moment order after fixing D. -/

variable {k l N p D V : ℕ} [Fact p.Prime]

def deadline (p D : ℕ) := p^(p^(D+4))+16

omit [Fact p.Prime] in
lemma huge (h : deadline p D ≤ k) :
    2^(V+4)+p^(p^(D+4)) ≤ 2^(V+k) := by
  have hh : p^(p^(D+4)) ≤ 2^(V+(k-1)) := by
    exact (Nat.lt_two_pow_self (n := p^(p^(D+4)))).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold deadline at h; omega))
  have hh' : 2^(V+4) ≤ 2^(V+(k-1)) :=
    Nat.pow_le_pow_right (by decide) (by unfold deadline at h; omega)
  apply (Nat.add_le_add hh' hh).trans
  rw [← mul_two,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  unfold deadline at h
  omega

lemma maximum {S : Finset Link} (hN : k ≤ N) (hs : Bounded p k l S)
    (hk : deadline p D ≤ k) (hc : S.card ≤ 2^(D*(2*k)))
    (ht : ∀ x ∈ S, (S.filter (Aligned l x)).card ≤ 2^(V+4)*p^(k-l)) :
    Risk (space p N) (2^(4*k))
      (fun w => ∀ x ∈ S, (fibre (extend w) k l S x).card ≤ 2^(V+3*k)) := by
  apply Risk.all (F := fun x w => (fibre (extend w) k l S x).card ≤ 2^(V+3*k))
    (2^(D*(2*k))) (by positivity) hc
  intro x hx
  let f := fun w : Draw p N => (fibre (extend w) k l S x).card^(D+4)
  apply Risk.markov (f := f) (T := (2^(V+3*k))^(D+4)) (by positivity)
  · apply le_trans (Nat.mul_le_mul_right _ (moment hN hs (ht _ hx) (le_refl (D+4))))
    rw [mul_right_comm]
    apply Nat.mul_le_mul_right
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (huge hk) _))
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  · intro w _ hw
    exact le_of_not_gt (fun he => (Nat.pow_lt_pow_left he (by omega : D+4 ≠ 0)).not_ge hw)

namespace Level
variable (d : Level)

def excess (D k l : ℕ) :=
  d.c.e*(k+l)+(d.b+1)*k - (d.c.h*l+D*(k-l))

def ceiling (D k l : ℕ) := 2^(d.excess D k l + 3*k)

def Uniform (D k l : ℕ) (R : Row p) :=
  d.c.Active k l → ∀ x ∈ d.links k l, (fibre R k l (d.links k l) x).card ≤ d.ceiling D k l

lemma entropy (hD : d.H ≤ D) (hl : l ≤ k) : (d.links k l).card ≤ 2^(D*(2*k)) := by
  rw [links,card_product]
  apply (Nat.mul_le_mul (d.pool_card k) (d.pool_card l)).trans
  rw [← pow_add,← mul_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul _ (by omega : k+l ≤ 2*k)
  have := d.c.room
  unfold H at hD
  omega

omit [Fact p.Prime] in
lemma possible (hp : 2^D ≤ p) (hl : l ≤ k) (hi : d.c.Active k l) (x) (hx : x ∈ d.links k l) :
    ((d.links k l).filter (Aligned l x)).card ≤ 2^(d.excess D k l+4)*p^(k-l) := by
  apply le_trans (d.pool_count hl hi hx)
  have hw : d.c.s.width k l * 2^(d.c.h*l) ≤ 2 * 2^(d.c.e*(k+l)) := by
    have hh := Nat.div_mul_le_self (2*d.c.s.P k*d.c.s.P l) (d.c.s.D^l)
    change d.c.s.width k l * d.c.s.D^l ≤ 2*d.c.s.P k*d.c.s.P l at hh
    rw [Tagged.Scheme.P,Tagged.Scheme.P,mul_assoc,← pow_add,← mul_add,d.c.s.D_power] at hh
    exact hh
  apply le_of_mul_le_mul_right _ (show 0 < 2^(d.c.h*l) by positivity)
  have hb : (2*d.B)^k = 2^((d.b+1)*k) := by rw [pow_mul,pow_succ,mul_comm 2 d.B]; rfl
  calc
    _ = 6 * (d.c.s.width k l * 2^(d.c.h*l)) * (2*d.B)^k := by ring
    _ ≤ 6 * (2*2^(d.c.e*(k+l))) * 2^((d.b+1)*k) := by
      rw [hb]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
    _ ≤ 2^4 * 2^(d.c.e*(k+l)) * 2^((d.b+1)*k) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ 2^(d.excess D k l+4)*(2^D)^(k-l)*2^(d.c.h*l) := by
      rw [← pow_add,← pow_add,← pow_mul,← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold excess
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))

lemma good (hp : 2^D ≤ p) (hD : d.H ≤ D) (hN : k ≤ N) (hl : l ≤ k)
    (hk : deadline p D ≤ k) :
    Risk (space p N) (2^(4*k)) (fun w => d.Uniform D k l (extend w)) := by
  by_cases ha : d.c.Active k l
  · have hb : Bounded p k l (d.links k l) := by
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) hD).trans hp
      intro x hx
      exact ⟨(d.small _ _ (mem_product.mp hx).1).mono hh,
        (d.small _ _ (mem_product.mp hx).2).mono hh⟩
    exact (maximum hN hb hk (d.entropy hD hl) (d.possible hp hl ha)).mono
      (fun _ _ h _ => h)
  · exact Risk.sure fun _ _ h => (ha h).elim

end Level

end Erdos749.Cascade
