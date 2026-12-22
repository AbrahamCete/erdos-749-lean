import Erdos749.FjordShore

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Two schedules: fixed depth for a thin basis, square-root depth to
beat every fixed power of the logarithm in a single calendar. -/

variable {F : Calendar} {H J : ℕ} {D B : ℕ → ℕ}
open scoped Pointwise

def height (m : ℕ) := m.sqrt+1

def fuel (K m : ℕ) := 2^(K*height m)

lemma height_mono : Monotone height := fun _ _ h => Nat.succ_le_succ (Nat.sqrt_le_sqrt h)

lemma height_square (m : ℕ) : m+1 ≤ height m*height m := Nat.lt_succ_sqrt m

lemma height_le (m : ℕ) : height m ≤ m+1 := Nat.succ_le_succ (Nat.sqrt_le_self _)

lemma height_pos (m : ℕ) : 1 ≤ height m := Nat.succ_pos _

lemma fuel_pos (K m : ℕ) : 1 ≤ fuel K m := Nat.one_le_two_pow

lemma fuel_mono (hk : K ≤ L) (hm : m ≤ n) : fuel K m ≤ fuel L n :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hk (height_mono hm))

lemma fuel_add (K L m : ℕ) : fuel (K+L) m = fuel K m*fuel L m := by
  rw [fuel,add_mul,pow_add]; rfl

lemma fuel_absorb (m c : ℕ) : c ≤ fuel c m :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ (height_pos _)))

lemma fuel_linear (m : ℕ) : m+1 ≤ fuel 2 m := by
  apply (height_square m).trans
  rw [fuel,two_mul,pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le

lemma fuel_power (m c : ℕ) : c^(height m + 1 + 1) ≤ fuel (c*3) m := by
  have hh : height m+1+1 ≤ 3*height m := by have := height_pos m; omega
  calc
    _ ≤ (2^c)^(3*height m) := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
      (Nat.pow_le_pow_right (by positivity) hh)
    _ = _ := by rw [← pow_mul,← mul_assoc,fuel]

def rootCost (J : ℕ) := J*3+2+1

lemma root_allowance (m J : ℕ) :
    allowance J (height m+1) (height m) m ≤ fuel (rootCost J) m := by
  rw [allowance,rootCost,fuel_add,fuel_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (fuel_power ..) (fuel_linear m)) (by simp [fuel])

lemma root_schedule : Schedule height height :=
  ⟨height_mono,height_mono,fun m => le_trans (Nat.le_succ _) (height_square m)⟩

lemma fixed_schedule (hd : 1 ≤ d) :
    Schedule (fun _ => d) (fun m => m/d+1) :=
  ⟨monotone_const,fun _ _ h => Nat.succ_le_succ (Nat.div_le_div_right h),
    fun m => by rw [mul_comm]; exact (Nat.lt_mul_div_succ m hd).le⟩

lemma Book.cost (h : Book C J D B F) (m : ℕ) (I : Set ℕ) :
    ∑ i ∈ range (2^m), peak (realize F I) i ≤
      (512*allowance J (D m+1) (B m) m + 32) * 2^m := by
  rw [add_mul,mul_assoc]
  exact (h.peak_sum ..).trans (Nat.add_le_add (Nat.mul_le_mul_left _ (h m).sum) le_rfl)

lemma Book.thin (h : Book C J (fun _ => d) B F) (I : Set ℕ) (x : ℕ) (hx : 0 < x) :
    preCount (realize F I) x ≤ (16+128*(C:ℝ)^(d+1))*√(x:ℝ) := by
  let k := Nat.log 4 x
  have h₁ : 2^k ≤ √(x:ℝ) := by
    refine le_sqrt_of_sq_le ?_
    rw [← pow_mul,mul_comm k,pow_mul,show (2:ℝ)^2=4 by norm_num]
    exact_mod_cast Nat.pow_log_le_self 4 hx.ne'
  have h₂ : (1:ℝ) ≤ √(x:ℝ) :=
    le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) h₁
  have hs := h.size (N:=x) (n:=k+1)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 4) x).le (Nat.lt_two_pow_self (n:=k)) I
  apply (Nat.cast_le (α:=ℝ)).mpr hs |>.trans
  push_cast
  rw [pow_succ 2 k]
  nlinarith only [h₂,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (C:ℝ)^(d+1))]

/-- Fixed depth gives a complete, thin basis. The total of the *maxima
on whole shells* costs one geometric branching factor times a harmonic
overhead. A simultaneous classical pointwise ceiling is retained. -/
theorem thin (hd : 1 ≤ d) :
    ∃ (A : Set ℕ) (K : ℕ), (∀ t, t ∈ A+A) ∧
      (∀ x : ℕ, 0 < x → preCount A x ≤ (K:ℝ)*√(x:ℝ)) ∧
      (∀ m : ℕ, ∑ i ∈ range (2^m), peak A i ≤ K*(m+1)*2^(m/d)*2^m) ∧
      (∀ m t : ℕ, t < 4^(2^m) → sumRep A t ≤ K*pace m) := by
  obtain ⟨C,J,hr⟩ := resources
  obtain ⟨F,h⟩ := calendar hr (fixed_schedule hd)
  let K := (16+128*C^(d+1)) + (1024*J^(d+1+1)+32)
  refine ⟨realize F Set.univ,K,h.full,?_,?_,?_⟩
  · intro x hx
    apply (h.thin _ _ hx).trans
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    exact_mod_cast (show 16+128*C^(d+1) ≤ K from Nat.le_add_right ..)
  · intro m
    refine (h.cost m _).trans (Nat.mul_le_mul_right _ ?_)
    rw [allowance,pow_succ 2 (m/d)]
    have he : 1 ≤ (m+1)*2^(m/d) := Nat.mul_pos (Nat.succ_pos _) (by positivity)
    have hh := Nat.mul_le_mul_right ((m+1)*2^(m/d))
      (show 1024*J^(d+1+1)+32 ≤ K from Nat.le_add_left ..)
    linarith only [hh,he]
  · intro m t ht
    refine (h.prefixes t ht _).trans ?_
    have he : 1 ≤ pace m := Nat.add_pos_left (Nat.succ_pos _) _
    have hh := Nat.mul_le_mul_right (pace m)
      (show 1024*J^(d+1+1)+32 ≤ K from Nat.le_add_left ..)
    linarith only [hh,he,show 0 ≤ J^(d+1+1)*pace m from Nat.zero_le _]

/-- A single complete basis with mean peak subpower in the number of shells. -/
theorem full :
    ∃ (A : Set ℕ) (K : ℕ), (∀ t, t ∈ A+A) ∧
      (∀ m : ℕ, ∑ i ∈ range (2^m), peak A i ≤ fuel K m * 2^m) ∧
      (∀ m : ℕ, (box A (4^(2^m))).card ≤ fuel K m * 2^(2^m)) := by
  obtain ⟨C,J,hr⟩ := resources
  obtain ⟨F,h⟩ := calendar hr root_schedule
  let K := 544+rootCost J
  have hh (m : ℕ) : 544*fuel (rootCost J) m ≤ fuel K m := by
    unfold K
    rw [fuel_add]
    exact Nat.mul_le_mul_right _ (fuel_absorb ..)
  refine ⟨realize F Set.univ,K,h.full,?_,?_⟩
  · intro m
    refine (h.cost m _).trans (Nat.mul_le_mul_right _ (le_trans ?_ (hh m)))
    have := root_allowance m J
    have := fuel_pos (rootCost J) m
    omega
  · intro m
    refine (h.size le_rfl le_rfl _).trans ?_
    have hc : C^(height m+1) ≤ fuel (rootCost J) m := by
      refine le_trans ?_ ((fuel_power m J).trans (fuel_mono (by unfold rootCost; omega) le_rfl))
      exact (Nat.pow_le_pow_left (by have := hr.room; omega) _).trans
        (Nat.pow_le_pow_right hr.pos (by omega))
    have h₁ := Nat.mul_le_mul_right (2^(2^m)) hc
    have h₂ := Nat.mul_le_mul_right (2^(2^m)) (hh m)
    have h₃ : 0 < fuel (rootCost J) m * 2^(2^m) :=
      Nat.mul_pos (fuel_pos ..) (by positivity)
    linarith only [h₁,h₂,h₃]

end Erdos749.Fjord
