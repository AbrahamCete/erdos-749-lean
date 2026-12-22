import Erdos749.BasinPinnacle

/-! No excluded shells in the high moment. Each dyadic shell
contributes the maximum of the actual representation function. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

variable (h : Route S Z c)


set_option exponentiation.threshold 4096 in
lemma ordinary (hj : j < n) (hg : ¬rough A j)
    (hw : Window (epoch n) n) :
    (pinnacle A j)^4004*n ≤ n^4004*(4*amp (epoch n)) := by
  have hh := (le_of_not_gt (mt rough_iff.mpr hg)).trans (Nat.pow_le_pow_left hj.le _)
  have hc := hw.ceil (show n ≤ 2*n by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : (1002:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  conv_lhs => rw [show 4004*1002 = (4008:ℕ)*1001 by decide,pow_mul]
  calc
    _ ≤ (n^4007)^1001 * n^1002 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
    _ = n^(4004*1002) * n := by
      rw [← pow_mul,← pow_add,show (4007:ℕ)*1001+1002 = 4004*1002+1 by decide,pow_succ]
    _ ≤ _ := Nat.mul_le_mul_left _ hc

include h in
set_option exponentiation.threshold 4096 in
lemma Route.moment (hn : S 0 ≤ n) (hw : Window (epoch n) n) :
    ∑ j ∈ range n, (pinnacle (stream Z) j)^4004 ≤
      n^4004 * (4*amp (epoch n)+#(surges (stream Z) n)) := by
  let A := stream Z
  let F (j : ℕ) := (pinnacle A j)^4004
  let U := surges A n
  let V := range n \ U
  have hu : U ⊆ range n := filter_subset ..
  have hv : V ⊆ range n := sdiff_subset
  have he : ∑ j ∈ U, F j ≤ n^4004*#U := by
    rw [mul_comm,← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ hj =>
      Nat.pow_le_pow_left (h.below hn (mem_range.mp (hu hj))) _
  have hg : ∑ j ∈ V, F j ≤ n^4004*(4*amp (epoch n)) := by
    have hp : 0 < n := (threshold_pos _).trans_le hw.lo
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [sum_mul,mul_comm _ n]
    apply le_trans _ (Nat.mul_le_mul_right _ ((card_le_card hv).trans (card_range _).le))
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro j hj
    have h₁ := mem_range.mp (hv hj)
    exact ordinary h₁ (fun hr => (mem_sdiff.mp hj).2 (surge.mpr ⟨h₁,hr⟩)) hw
  change ∑ j ∈ range n, F j ≤ _
  rw [← sum_sdiff hu,mul_add]
  exact Nat.add_le_add hg he

include h in
set_option exponentiation.threshold 4096 in
lemma Route.higher (hn : S 0 ≤ n) (hw : Window (epoch n) n) (hp : 4004 ≤ d) :
    ∑ j ∈ range n, (pinnacle (stream Z) j)^d ≤
      n^d * (4*amp (epoch n)+#(surges (stream Z) n)) := by
  let F (j : ℕ) := pinnacle (stream Z) j
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hp
  calc
    _ ≤ ∑ j ∈ range n, (F j)^4004*n^b := by
      exact sum_le_sum fun j hj => by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h.below hn (mem_range.mp hj)) _)
    _ = (∑ j ∈ range n, (F j)^4004) * n^b := (sum_mul ..).symm
    _ ≤ _ := by
      rw [pow_add,mul_right_comm (n^4004)]
      exact Nat.mul_le_mul_right _ (h.moment hn hw)

include h in
set_option exponentiation.threshold 4096 in
lemma Route.integrated : ∀ᶠ n in atTop, ∀ d ≥ 4004,
    (∑ j ∈ range n, (pinnacle (stream Z) j)^d)^1002 ≤ (n^d*2^1048)^1002*n := by
  filter_upwards [eventually_ge_atTop (S 0),
    eventually_ge_atTop (threshold (S 0 + 2048))] with n hn ht
  intro d hd
  have hw := epoch_window (by omega : 2048 ≤ S 0+2048) ht
  have ha : S 0 ≤ amp (epoch n) :=
    (show S 0 ≤ epoch n by have := threshold_le ht; omega).trans Nat.lt_two_pow_self.le
  have he : 4*amp (epoch n)+#(surges (stream Z) n) ≤ 2^1048*amp (epoch n) := by
    refine (Nat.add_le_add_left ((h.tally hn).trans (Nat.add_le_add_right ha _)) _).trans ?_
    rw [← one_add_mul,← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  apply (Nat.pow_le_pow_left ((h.higher hn hw hd).trans (Nat.mul_le_mul_left _ he)) _).trans
  rw [← mul_assoc,mul_pow,← scale_id]
  exact Nat.mul_le_mul_left _ (by have := hw.spacing; omega)

/-- A strict power gain over logarithmic peak growth, averaged over
dyadic shells, with no excluded shells and arbitrarily high fixed moments. -/
theorem moments : ∃ A : Set ℕ,
    (A+A).lowerDensity = 1 ∧
    (∀ᶠ t in atTop, Nat.log 2 t * #(misses A 0 t)^1002 ≤ (2^20*t)^1002) ∧
    (∀ᶠ n in atTop, #(surges A n)^1002 ≤ (2^1047)^1002*n) ∧
    (∀ᶠ n in atTop, ∀ d ≥ 4004,
      (∑ j ∈ range n, (pinnacle A j)^d)^1002 ≤ (n^d*2^1048)^1002*n) := by
  obtain ⟨_,Z,_,h⟩ := ongoing
  exact ⟨stream Z,h.complete,h.deficit,h.sparse,h.integrated⟩

end Erdos749.Basin
