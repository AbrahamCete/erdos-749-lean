import Erdos749.TrapCost

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {L : ℕ}

lemma detects.factorial_cost (hd : detects D E H m k) (hc : ∀ n, sumRep D n < k)
    (hk : k ≤ m) (hm : m ≤ H) :
    k.factorial * (H + 1 - k)^k ≤ E.card * ((m-1)*m)^k := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial H k)).trans ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hd.cost hc hk hm))).trans ?_
  rw [mul_pow]
  calc
    _ = E.card * ((m-1).descFactorial k * m.descFactorial k) := by
      simp only [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.descFactorial_le_pow _ _) (Nat.descFactorial_le_pow _ _))

lemma detects.many (hd : detects D E H m k) (hc : ∀ n, sumRep D n < k)
    (hk : k ≤ m) (hm : m ≤ H) (hp : 1 < m) (hr : r*((m-1)*m) ≤ H + 1 - k) :
    k.factorial * r^k ≤ E.card := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ((m-1)*m)^k by
    have hh : 0 < m-1 := by omega
    positivity)
  rw [mul_assoc,← mul_pow]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr k)).trans
    (hd.factorial_cost hc hk hm)

lemma parameters (hl : 0 < L) :
    L+2 ≤ floorSize L + 1 ∧ floorSize L + 1 ≤ width L ∧ 1 < floorSize L + 1 ∧
    2^(42*L)*(floorSize L * (floorSize L + 1)) ≤ width L + 1 - (L+2) := by
  have hp : L < floorSize L :=
    (Nat.lt_two_pow_self (n := L)).trans_le (Nat.pow_le_pow_right (by decide)
      (by omega : L ≤ 11*L))
  have hg : floorSize L ≤ 2^(64*L) :=
    Nat.pow_le_pow_right (by decide) (by omega : 11*L ≤ 64*L)
  have he : 2^(42*L)*(floorSize L * floorSize L) = 2^(64*L) := by
    unfold floorSize
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have ht : 2*(2^(64*L)) ≤ width L := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega : 64*L+1 ≤ 65*L)
  have ha : 2^(42*L)*floorSize L + floorSize L ≤ 2^(64*L) := by
    have hr : 2^(42*L) ≤ 2^(42*L) * floorSize L :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hu : floorSize L ≤ 2^(42*L)*floorSize L :=
      Nat.le_mul_of_pos_left _ (by positivity)
    rw [← he,← mul_assoc]
    exact (show 2^(42*L) * floorSize L + floorSize L ≤ 2^(42*L)*floorSize L*2 by omega).trans
      (Nat.mul_le_mul_left _ (by omega))
  rw [mul_add,mul_one,mul_add,he]
  omega

theorem reach_lower (hl : 0 < L)
    (hd : detects D E (width L) (floorSize L+1) (L+2))
    (hc : ∀ n, sumRep D n ≤ L+1) :
    2^(42*L^2) ≤ E.card := by
  obtain ⟨hk,hm,hp,hr⟩ := parameters hl
  have hh := hd.many (fun n => Nat.lt_succ_of_le (hc n)) hk hm hp
    (r := 2^(42*L)) (by simpa using hr)
  refine le_trans ?_ ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans hh)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

/-- The number of target sums, not just the largest target,
must already be exponential in L squared. -/
theorem sharp_reach (hl : 3 ≤ L) (hf : F ⊆ range (2^L))
    (hc : 4 ≤ c) (hu : c ≤ L+1) (hd : ∀ n, ways F F n ≤ c) :
    (∃ G : Finset ℕ, G ⊆ range (2^(1024*L^2)) ∧ G ∩ range (2^L) = F ∧
      (∀ n, ways G G n ≤ c) ∧ push G L) ∧
    (∀ (D : Set ℕ) (E : Finset ℕ), (∀ n, sumRep D n ≤ c) →
      detects D E (width L) (floorSize L+1) (L+2) → 2^(42*L^2) ≤ E.card) := by
  refine ⟨frozen (by omega) hf hc hd,fun _ _ h t =>
    reach_lower (by omega) t (fun n => (h n).trans hu)⟩

end Erdos749.Trap
