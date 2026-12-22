import Erdos749.FjordAppend

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! The shell ledger. A block can have a large entry at its start but
the whole row costs only a harmonic factor. -/

variable {F G : Calendar} {H J : ℕ}

def pace (m : ℕ) := m+1 + (2^(m+1)/(m+1)+1)

lemma pace_mono : Monotone pace := by
  refine monotone_nat_of_le_succ (fun m => ?_)
  unfold pace
  refine Nat.add_le_add (by omega) (Nat.succ_le_succ ?_)
  rw [Nat.le_div_iff_mul_le (by omega)]
  have he := Nat.div_mul_le_self (2^(m+1)) (m+1)
  rw [pow_succ 2 (m+1)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ he)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

lemma band_pow (m : ℕ) : band (2^m) = m := Nat.log_pow (by decide) _

lemma price_top (ha : a ≤ 2^m) (v : ℕ) : price a v ≤ pace m := by
  have hh : band a ≤ m := (band_mono ha).trans_eq (band_pow m)
  refine le_trans ?_ (pace_mono hh)
  exact Nat.add_le_add le_rfl ((min_le_left ..).trans
    (Nat.succ_le_succ (Nat.div_le_div_right (band_upper a))))

lemma harmonic (w a : ℕ) : (∑ v ∈ range (2^w), toll a v) ≤ (w+1)*(a+1) + 2^w := by
  induction w with
  | zero => simp [toll]
  | succ w ih =>
    rw [pow_succ,mul_two,sum_range_add]
    have hb : (∑ v ∈ range (2^w), toll a (2^w+v)) ≤ a+1 + 2^w := by
      calc
        _ ≤ ∑ _ ∈ range (2^w), ((a+1)/2^w + 1) := by
          apply sum_le_sum
          intro v _
          exact Nat.succ_le_succ (Nat.div_le_div_left (by omega) (by positivity))
        _ ≤ _ := by
          simp only [sum_const,card_range,smul_eq_mul,mul_add,mul_one]
          exact Nat.add_le_add_right (Nat.mul_div_le ..) _
    rw [add_mul (w+1) 1,one_mul]
    omega

lemma sum_price (ha : a ≤ 2^m) (hw : w ≤ m) :
    (∑ v ∈ range (2^w), price a v) ≤ 4*((m+1)*2^m) := by
  have hh : band a ≤ m := (band_mono ha).trans_eq (band_pow m)
  have he : 2^w ≤ 2^m := Nat.pow_le_pow_right (by decide) hw
  calc
    _ ≤ ∑ v ∈ range (2^w), (m+1+toll a v) := sum_le_sum (fun _ _ =>
      Nat.add_le_add (Nat.succ_le_succ hh) (min_le_right ..))
    _ ≤ 2^w*(m+1) + ((w+1)*(a+1)+2^w) := by
      rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
      exact Nat.add_le_add le_rfl (harmonic ..)
    _ ≤ _ := by
      have h' : 0 < 2^m := by positivity
      have h₁ := Nat.mul_le_mul (show w+1 ≤ m+1 by omega) (show a+1 ≤ 2^m*2 by omega)
      have h₂ := Nat.mul_le_mul_left (m+1) he
      have h₃ := Nat.le_mul_of_pos_left (2^m) (show 0 < m+1 by omega)
      rw [mul_comm (2^w)]
      rw [← mul_assoc] at h₁
      omega

def totalLoad (F : Calendar) (n : ℕ) := ∑ i ∈ range n, load F i

lemma totalLoad_copy (he : ∀ i < n, G i = F i) : totalLoad G n = totalLoad F n := by
  apply sum_congr rfl
  intro i hi
  exact load_copy (fun j hj => he _ (hj.trans_lt (mem_range.mp hi)))

lemma totalLoad_step (F : Calendar) (n k : ℕ) :
    totalLoad F (n+k) = totalLoad F n + ∑ v ∈ range k, load F (n+v) :=
  sum_range_add ..

lemma totalLoad_mono (F : Calendar) : Monotone (totalLoad F) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

structure Resources (C J : ℕ) : Prop where
  fleet : Fleet C
  large : 64 ≤ J
  room : 2*C ≤ J
  levies : ∀ d, 8*levy C (C^(d+1)) ≤ J^(d+1)

lemma levy_eq (C d : ℕ) :
    8*levy C (C^d) = (8*levy C 1) * (C^5001)^d := by
  unfold levy budget reserve
  rw [mul_pow 128,← pow_mul,mul_comm d,pow_mul,← pow_mul C 5001 d,
    show (5001:ℕ) = 5000+1 by rfl,add_mul,pow_add,one_mul]
  simp only [mul_one]
  rw [← pow_mul]
  simp only [mul_assoc]

theorem resources : ∃ C J, Resources C J := by
  obtain ⟨C,h⟩ := fleet
  let L := 8*levy C 1
  let J := 64+2*C+(L+1)*C^5001
  refine ⟨C,J,h,le_trans (Nat.le_add_right ..) (Nat.le_add_right ..),
    le_trans (Nat.le_add_left ..) (Nat.le_add_right ..),?_⟩
  intro d
  rw [levy_eq]
  have he : L ≤ (L+1)^(d+1) := le_trans (Nat.le_succ _) (Nat.le_self_pow (by omega) _)
  have hh := Nat.mul_le_mul_right ((C^5001)^(d+1)) he
  rw [← mul_pow] at hh
  exact hh.trans (Nat.pow_le_pow_left (Nat.le_add_left ..) _)

lemma Resources.pos (h : Resources C J) : 1 ≤ J := (by decide : 1 ≤ 64).trans h.large

lemma Resources.power (h : Resources C J) (d : ℕ) : 1 ≤ C^d :=
  one_le_pow₀ h.fleet.pos

lemma Resources.reserve (h : Resources C J) (d : ℕ) :
    4*levy C (C^(d+1)) + C*J^(d+1) ≤ J^(d+1+1) := by
  have h₁ := h.levies d
  have h₂ := Nat.mul_le_mul_right (J^(d+1)) h.room
  have h₃ := Nat.le_mul_of_pos_left (J^(d+1)) h.pos
  rw [pow_succ' _ (d+1)]
  rw [mul_assoc] at h₂
  omega

end Erdos749.Fjord
