import Erdos749.CubicWeights
import Erdos749.CubeSeparation

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

/-- A law for the number of strict unordered pairs, matching an actual
product draw at n through degree t. It may depend on n. -/
def Matches (a : Coin) (t g n : ℕ) :=
  ∃ (s : Finset ℕ) (u : ℕ → ℝ), (∀ i ∈ s, 1 ≤ i ∧ i ≤ g ∧ 0 ≤ u i) ∧
    ∀ j ≤ t, ∑ i ∈ s, u i*fall j i = moment a j n

theorem nine : ∀ᶠ n in atTop, Matches coin 3 4 n := by
  filter_upwards [weight_pos] with n hn
  exact ⟨support,weight n,fun i hi =>
    ⟨((support_iff _).mp hi).1,((support_iff _).mp hi).2,(hn i hi).le⟩,fun _ => matching n⟩

def mix (a : Coin) (n i : ℕ) (f : ℕ → ℝ) :=
  (1-midProb a n)*f (2*i)+midProb a n*f (2*i+1)

lemma observed (a : Coin) (n i : ℕ) (k : Key) :
    mix a n i (obs k) = (if k.1 then midProb a n else 1)*fall k.2 i := by
  unfold mix obs
  rcases k with ⟨x,j⟩
  have h₀ : (2*i)%2 = 0 := by omega
  have h₁ : (2*i+1)%2 = 1 := by omega
  have h₂ : (2*i+1)/2 = i := by omega
  have h₃ : (2*i)/2 = i := by omega
  cases x <;> simp only [h₀,h₁,h₂,h₃,Nat.cast_one,Nat.cast_zero] <;> simp
  ring

/-- At every large enough target the joint vector of all readouts
lies in the convex hull of those at ordered counts 2,...,9. -/
theorem nine_exact : ∀ᶠ n in atTop,
    (∀ i ∈ support, 0 < weight n i) ∧ (∑ i ∈ support, weight n i) = 1 ∧
    ∀ m > n, ∀ k : Key, k.2 ≤ 3 →
    coin.E (range m) (reading n k) = ∑ i ∈ support, weight n i*mix coin n i (obs k) := by
  filter_upwards [weight_pos] with n hn
  refine ⟨hn,mass n,?_⟩
  intro m hm k hk
  rw [readout _ _ hm]
  change _ * moment coin k.2 n = _
  rw [← matching n hk,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [observed]; ring

def score (s : Finset Key) (c : Key → ℝ) (r : ℕ) := ∑ k ∈ s, c k*obs k r

lemma score_mix (a : Coin) (n i : ℕ) (s : Finset Key) (c : Key → ℝ) :
    mix a n i (score s c) = ∑ k ∈ s, c k*mix a n i (obs k) := by
  unfold score mix
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma Matches.nonneg {a : Coin} {n t g m : ℕ} (h : Matches a t g n) (hm : n < m)
    {s : Finset Key} {c : Key → ℝ} (ht : ∀ k ∈ s, k.2 ≤ t)
    (hp : ∀ r, 2 ≤ r → r ≤ 2*g+1 → 0 ≤ score s c r) :
    0 ≤ a.E (range m) (fun F => score s c (sumRep (F : Set ℕ) n)) := by
  obtain ⟨I,u,hu,he⟩ := h
  have hmom (k : Key) (hk : k ∈ s) :
      a.E (range m) (reading n k) = ∑ i ∈ I, u i*mix a n i (obs k) := by
    rw [readout _ _ hm]
    change _ * moment a k.2 n = _
    rw [← he _ (ht k hk),Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [observed]; ring
  have hid : a.E (range m) (fun F => score s c (sumRep (F : Set ℕ) n)) =
      ∑ i ∈ I, u i*mix a n i (score s c) := by
    change a.E _ (fun F => ∑ k ∈ s, c k*reading n k F) = _
    simp only [Coin.sum,Coin.scale,score_mix,Finset.mul_sum]
    rw [sum_comm (s := I)]
    refine sum_congr rfl fun k hk => ?_
    rw [hmom k hk,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hid]
  have hmid : 0 ≤ midProb a n ∧ midProb a n ≤ 1 := by
    unfold midProb
    split
    · exact ⟨a.pos _,a.bound _⟩
    · norm_num
  apply sum_nonneg
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := hu i hi
  exact mul_nonneg h₃ (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hmid.2) (hp _ (by omega) (by omega)))
    (mul_nonneg hmid.1 (hp _ (by omega) (by omega))))

end Erdos749.Moment.Cubic
