import Erdos749.Frame

open Finset Real Filter
open scoped Pointwise Classical
noncomputable section
namespace Erdos749.Width

/-!
Difference energy tests for row and column occupancies. Rows at cut j
share the quotient by 4^j. Columns share the remainder.
-/

def diffs (F : Finset ℕ) := (pairs F).image gap
def delta (F : Finset ℕ) := countAt (pairs F) gap

def addEnergy (F : Finset ℕ) := ∑ d ∈ diffs F, delta F d ^ 2

lemma delta_nn (F : Finset ℕ) (d : ℤ) : 0 ≤ delta F d := Nat.cast_nonneg _

lemma diff_eq (F : Finset ℕ) :
    addEnergy F = collisions (pairs F) total (fun _ _ => 1) := by
  have h := collisions_count (f := gap) (S := pairs F) (T := diffs F)
    (fun p hp => mem_image_of_mem gap hp) (fun _ => 1)
  simp only [one_mul] at h
  change _ = addEnergy F at h
  rw [← h]
  let S := pairs F ×ˢ pairs F
  let sw := fun z : Pair × Pair => ((z.1.1,z.2.2),(z.2.1,z.1.2))
  have hs : ∀ z ∈ S, sw z ∈ S := by
    simp [sw, S, pairs, and_comm, and_assoc, and_left_comm]
  unfold collisions
  rw [← sum_product', ← sum_product']
  refine sum_bij' (fun z _ => sw z) (fun z _ => sw z) hs hs
    (fun z _ => rfl) (fun z _ => rfl) ?_
  intro z _
  exact ite_congr (by dsimp only [sw, gap, total]; apply propext; omega)
    (fun _ => rfl) (fun _ => rfl)

theorem addEnergy_le {F : Finset ℕ} {C : ℝ} (hc : BoundedRep F C) :
    addEnergy F ≤ C * (F.card : ℝ)^2 := by
  rw [diff_eq, collisions]
  calc
    _ = ∑ p ∈ pairs F, reps F (total p) := by
      refine sum_congr rfl fun p _ => ?_
      rw [reps, ← mass_one, mass, sum_filter]
      exact sum_congr rfl fun q _ => by simp only [eq_comm (a := total p)]
    _ ≤ ∑ _ ∈ pairs F, C := sum_le_sum fun p _ => hc (total p)
    _ = _ := by simp [pairs, sq, mul_comm]

def same (F : Finset ℕ) (f : ℕ → ℕ) :=
  ∑ a ∈ F, countAt F f (f a)

lemma same_nn (F : Finset ℕ) (f : ℕ → ℕ) : 0 ≤ same F f :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma same_eq (F : Finset ℕ) (f : ℕ → ℕ) :
    same F f = ∑ p ∈ pairs F, if f p.1 = f p.2 then (1:ℝ) else 0 := by
  rw [sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [← mass_one, mass, sum_filter]
  exact sum_congr rfl fun b _ => by simp only [eq_comm (a := f a)]

lemma same_le_test {F P : Finset ℕ} (hP : P ⊆ F) {B : ℕ → Finset ℤ} {i : ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ pairs P, f p.1 = f p.2 → gap p ∈ B i) :
    same P f / 2^i ≤ test (diffs F) B (delta F) i := by
  rw [test, delta, ← group_count (S := pairs F) (f := gap)
    (fun p hp => show gap p ∈ diffs F from mem_image_of_mem gap hp) (window B i)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show pairs P ⊆ pairs F from product_subset_product hP hP)
    (fun _ _ _ => (window_bound _ _ _).1))
  rw [same_eq, Finset.sum_div]
  refine sum_le_sum fun p hp => ?_
  split
  next he => rw [window, ite_eq_left (h p hp he)]
  · rw [zero_div]
    exact (window_bound _ _ _).1

def small (i : ℕ) := Finset.Ico (-((4:ℤ)^i)) ((4:ℤ)^i)
def multiples (m i : ℕ) := (small i).image (fun z => z * (4:ℤ)^(m-i))

lemma small_size (i : ℕ) : (small i).card ≤ 2*4^i := by
  rw [small, Int.card_Ico, show (4:ℤ)^i = ((4^i:ℕ):ℤ) by push_cast; rfl]
  omega

lemma multiples_size (m i : ℕ) : (multiples m i).card ≤ 2*4^i :=
  card_image_le.trans (small_size i)

def quotient (j a : ℕ) := a / 4^j
def residue (j a : ℕ) := a % 4^j

lemma quotient_small (j : ℕ) (p : Pair) (h : quotient j p.1 = quotient j p.2) :
    gap p ∈ small j := by
  have ha := Nat.mod_add_div p.1 (4^j)
  have hb := Nat.mod_add_div p.2 (4^j)
  unfold quotient at h
  rw [h] at ha
  have : (4:ℤ)^j = ((4^j:ℕ):ℤ) := by push_cast; rfl
  rw [gap, small, mem_Ico, this]
  have := Nat.mod_lt p.1 (show 0 < 4^j by positivity)
  have := Nat.mod_lt p.2 (show 0 < 4^j by positivity)
  omega

lemma residue_multiple {m j : ℕ} (hj : j ≤ m) {F : Finset ℕ} (hF : F ⊆ range (4^m))
    {p : Pair} (hp : p ∈ pairs F) (h : residue j p.1 = residue j p.2) :
    gap p ∈ multiples m (m-j) := by
  have hq (a : ℕ) (ha : a ∈ F) : a / 4^j < 4^(m-j) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hj]
    exact mem_range.mp (hF ha)
  have h₁ := hq p.1 (mem_product.mp hp).1
  have h₂ := hq p.2 (mem_product.mp hp).2
  refine mem_image.mpr ⟨(↑(p.1 / 4^j):ℤ) - ↑(p.2 / 4^j), ?_, ?_⟩
  · have hsmall : ∀ a b c : ℕ, a < c → b < c → (-(c:ℤ) ≤ (a:ℤ) - b ∧ (a:ℤ)-b < c) :=
      fun _ _ _ _ _ => by omega
    rw [small, mem_Ico, show (4:ℤ)^(m-j) = ((4^(m-j):ℕ):ℤ) by push_cast; rfl]
    exact hsmall _ _ _ h₁ h₂
  · rw [Nat.sub_sub_self hj, sub_mul, mul_comm (↑(p.1 / 4^j):ℤ),
      mul_comm (↑(p.2 / 4^j):ℤ), gap]
    have ha := Nat.mod_add_div p.1 (4^j)
    have hb := Nat.mod_add_div p.2 (4^j)
    unfold residue at h
    rw [h] at ha
    have := congrArg (Nat.cast : ℕ → ℤ) ha
    have := congrArg (Nat.cast : ℕ → ℤ) hb
    push_cast at *
    omega

theorem row_frame {F : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}
    (hP : ∀ i ∈ range (m+1), P i ⊆ F) :
    ∑ i ∈ range (m+1), (same (P i) (quotient i) / 2^i)^2 ≤ 6 * addEnergy F := by
  apply le_trans _ (frame (diffs F) (m := m+1) (B := small) (D := delta F)
    (fun i _ => small_size i) (fun d _ => delta_nn _ d))
  refine sum_le_sum fun i hi => pow_le_pow_left₀
    (div_nonneg (same_nn _ _) (by positivity)) ?_ _
  exact same_le_test (hP i hi) (fun p _ h => quotient_small i p h)

theorem column_frame {F : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ} (hF : F ⊆ range (4^m))
    (hP : ∀ i ∈ range (m+1), P i ⊆ F) :
    ∑ i ∈ range (m+1), (same (P i) (residue i) / 2^(m-i))^2 ≤ 6 * addEnergy F := by
  have hh := frame (diffs F) (m := m+1) (B := multiples m) (D := delta F)
    (fun i _ => multiples_size m i) (fun d _ => delta_nn _ d)
  rw [← sum_range_reflect, Nat.add_sub_cancel] at hh
  apply le_trans _ hh
  refine sum_le_sum fun i hi => pow_le_pow_left₀
    (div_nonneg (same_nn _ _) (by positivity)) ?_ _
  have hx : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact same_le_test (hP i hi)
    (fun p hp he => residue_multiple hx (Subset.trans (hP i hi) hF) hp he)

end Erdos749.Width
