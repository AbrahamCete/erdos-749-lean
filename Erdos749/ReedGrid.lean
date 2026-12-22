import Erdos749.ReedPrimes

/-! Reservation and modulus bookkeeping for an unbounded sequence of
compatible consecutive resets. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

def index (D : ℕ) := Nat.log 2 D / 1002

def point (d : ℕ) : Word :=
  if hd : 64 ≤ d then (have_place hd).choose else 0

def reserve (D : ℕ) : Bed := (Icc 64 D).image point

def chart (S : Finset ℕ) := ∏ d ∈ S, point d
def length (S : Finset ℕ) := ∏ d ∈ S, period d
def spent (S : Finset ℕ) := ∑ d ∈ S, Scale.error d

variable {S : Finset ℕ} {D D' d h j r : ℕ}

lemma low (h : D ≠ 0) : 2^(1002*index D) ≤ D :=
  (Nat.pow_le_pow_right (by decide)
    (Nat.mul_div_le (Nat.log 2 D) 1002)).trans (Nat.pow_log_le_self _ h)

lemma high (D : ℕ) : D < 2^(1002*(index D+1)) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold index; omega))

lemma at_power (j : ℕ) : index (2^(1002*j)) = j := by
  rw [index,Nat.log_pow (by decide),Nat.mul_div_cancel_left _ (by decide)]

lemma index_mono (h : D ≤ D') : index D ≤ index D' :=
  Nat.div_le_div_right (Nat.log_mono_right h)

lemma point_ok (hd : 64 ≤ d) : Irreducible (point d) ∧ (point d).natDegree = d := by
  rw [point,dite_eq_left hd]
  exact (have_place hd).choose_spec

lemma reserved (hd : 64 ≤ d) (he : d ≤ D) : point d ∈ reserve D :=
  mem_image.mpr ⟨d,mem_Icc.mpr ⟨hd,he⟩,rfl⟩

lemma reserve_clean (D : ℕ) : Clean (reserve D) := by
  intro x hx y hy he
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨e,he',rfl⟩ := mem_image.mp hy
  rw [(point_ok (mem_Icc.mp hd).1).2,(point_ok (mem_Icc.mp he').1).2] at he
  rw [he]

lemma reserve_mono (h : D ≤ D') : reserve D ⊆ reserve D' :=
  image_subset_image (Icc_subset_Icc le_rfl h)

lemma chart_degree (hs : ∀ r ∈ S, 64 ≤ r) : (chart S).natDegree = load S := by
  rw [chart,natDegree_prod S point (fun _ hr => (point_ok (hs _ hr)).1.ne_zero)]
  exact sum_congr rfl fun r hr => (point_ok (hs r hr)).2

lemma chart_separate (hs : ∀ r ∈ S, 64 ≤ r) (ha : 64 ≤ h) (hh : h ∉ S) :
    IsCoprime (chart S) (point h) := by
  refine IsCoprime.prod_left fun i hi => coprime_places
    (point_ok (hs i hi)).1 (point_ok ha).1 ?_
  rw [(point_ok (hs i hi)).2,(point_ok ha).2]
  exact fun e => hh (e ▸ hi)

lemma length_separate (hs : ∀ r ∈ S, r.Prime ∨ ∃ e, r = 2^e)
    (ha : 64 ≤ h) (hp : h.Prime) (hh : h ∉ S) :
    (length S).Coprime (period h) := by
  refine Nat.coprime_prod_left_iff.mpr fun i hi => period_coprime ?_
  rcases hs i hi with hu|⟨e,rfl⟩
  · exact (Nat.coprime_primes hu hp).mpr fun he => hh (he ▸ hi)
  · exact (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).pow_left _

lemma inside_load (hd : d ∈ S) : d ≤ load S :=
  single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hd

lemma spent_small (hs : ∀ r ∈ S, j ≤ r) (hj : j ≤ load S) :
    spent S ≤ 2 * Scale.error j := by
  let T := Ico j (load S + 1)
  have he : S ⊆ T := fun i hi => mem_Ico.mpr ⟨hs i hi,Nat.lt_succ_of_le (inside_load hi)⟩
  have hh : ∑ i ∈ T, (Scale.error (i+1)-Scale.error i) =
      Scale.error (load S+1)-Scale.error j :=
    sum_Ico_sub Scale.error (hj.trans (Nat.le_succ _))
  have hd : (∑ i ∈ T, Scale.error i) = (-2)*∑ i ∈ T, (Scale.error (i+1)-Scale.error i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold Scale.error
    rw [pow_succ]
    ring
  refine (sum_le_sum_of_subset_of_nonneg he (fun i _ _ => (Scale.error_pos i).le)).trans ?_
  rw [hd,hh]
  linarith [Scale.error_pos (load S+1)]

end Power

end Erdos749.Reed
