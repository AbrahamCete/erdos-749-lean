import Erdos749.QuintTicket

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

/-! The centred expansion fixes the coefficient at the empty set and
at each balanced eight-set. At sizes nine and ten we choose just enough
extra coefficients to kill the forbidden monomials at ordered cap eight.
No positivity of the resulting signed measure is assumed. -/

variable {X Y S T : V} {n i : ℕ} {a : Coin}

def eight (X : V) : ℝ := if Balanced X then -(1/2) else 0
def nine (X : V) : ℝ :=
  if X.card = 9 ∧ Mirror X then -1 - ∑ F ∈ X.powerset, eight F else 0
def ten (X : V) : ℝ :=
  if X.card = 10 ∧ Mirror X then -1 - ∑ F ∈ X.powerset, (eight F + nine F) else 0
def bump (X : V) := eight X + nine X + ten X
def coeff (X : V) : ℝ := (if X = ∅ then 1 else 0) + bump X
def kernel (a : Coin) (X : V) := wt a X * ∑ F ∈ X.powerset, coeff F

lemma bump_mem (h : bump X ≠ 0) : 8 ≤ X.card ∧ X.card ≤ 10 ∧ Mirror X := by
  unfold bump eight nine ten at h
  rw [balanced_iff] at h
  split_ifs at h <;> first | exact ⟨by omega,by omega,by tauto⟩ | norm_num at h

lemma bump_small (hx : X.card < 8) : bump X = 0 := by
  by_contra h
  exact hx.not_ge (bump_mem h).1

lemma bump_eight (hx : X.card = 8) : bump X = eight X := by
  simp [bump,nine,ten,hx]

lemma eight_bound (X) : |eight X| ≤ 1 := by unfold eight; split <;> norm_num

lemma ceiling {X : V} {f : V → ℝ} {M : ℝ} (hh : ∀ F, |f F| ≤ M) :
    |∑ F ∈ X.powerset, f F| ≤ ↑(2^X.card:ℕ)*M := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := X.powerset) fun F _ => hh F).trans
  rw [sum_const,nsmul_eq_mul,card_powerset]

lemma nine_bound (X) : |nine X| ≤ 513 := by
  unfold nine
  split
  next h =>
    have he := ceiling (X := X) eight_bound
    rw [h.1] at he
    norm_num at he
    apply (abs_sub _ _).trans
    norm_num
    linarith
  · norm_num

lemma ten_bound (X) : |ten X| ≤ 600000 := by
  unfold ten
  split
  next h =>
    have he := ceiling (X := X) (f := fun F => eight F + nine F) (M := 514)
      (fun F => (abs_add_le _ _).trans (by linarith [eight_bound F,nine_bound F]))
    rw [h.1] at he
    norm_num at he
    apply (abs_sub _ _).trans
    norm_num
    linarith
  · norm_num

lemma bump_bound (X) : |bump X| ≤ 1000000 := by
  unfold bump
  exact (abs_add_le _ _).trans (by
    linarith [abs_add_le (eight X) (nine X),eight_bound X,nine_bound X,ten_bound X])

lemma coeff_sum (X : V) :
    ∑ F ∈ X.powerset, coeff F = 1 + ∑ F ∈ X.powerset, bump F := by
  simp [coeff,sum_add_distrib]

lemma agrees (a : Coin) (hx : X.card ≤ 8) : kernel a X = Octa.kernel a X := by
  rw [kernel,coeff_sum,sum_eq_single_of_mem X (mem_powerset.mpr (subset_refl _))]
  · have hh : bump X = eight X := by
      rcases lt_or_eq_of_le hx with h|h
      · rw [bump_small h,eight,ite_eq_right (fun g => h.ne g.card)]
      · exact bump_eight h
    rw [hh,eight,Octa.kernel]
    split <;> ring
  · intro F hF hn
    exact bump_small (lt_of_lt_of_le (card_lt_card ⟨mem_powerset.mp hF,
      fun h => hn (Subset.antisymm (mem_powerset.mp hF) h)⟩) hx)

lemma forbidden (a : Coin) (h : Mirror X) (hx : X.card = 9 ∨ X.card = 10) :
    kernel a X = 0 := by
  rw [kernel,coeff_sum]
  have h₀ (F) (hF : F ∈ X.powerset) (hne : F ≠ X) : F.card < X.card :=
    card_lt_card ⟨mem_powerset.mp hF,fun h => hne (Subset.antisymm (mem_powerset.mp hF) h)⟩
  rcases hx with g|g
  · simp only [bump,sum_add_distrib]
    rw [sum_eq_single_of_mem X (f := nine) (mem_powerset.mpr (subset_refl _)),
      sum_eq_zero (f := ten),nine,ite_eq_left ⟨g,h⟩]
    · ring
    · intro F hF
      have := card_le_card (mem_powerset.mp hF)
      rw [ten,ite_eq_right (by rintro ⟨z,_⟩;omega)]
    · intro F hF hn
      have := h₀ F hF hn
      rw [nine,ite_eq_right (by rintro ⟨z,_⟩;omega)]
  · rw [show (∑ F ∈ X.powerset, bump F) =
        (∑ F ∈ X.powerset, (eight F + nine F)) + ∑ F ∈ X.powerset, ten F by
          simp only [bump,sum_add_distrib],
        sum_eq_single_of_mem X (f := ten) (mem_powerset.mpr (subset_refl _)),ten,
        ite_eq_left ⟨g,h⟩]
    · ring
    · intro F hF hn
      have := h₀ F hF hn
      rw [ten,ite_eq_right (by rintro ⟨z,_⟩;omega)]

end Erdos749.Moment.Quint
