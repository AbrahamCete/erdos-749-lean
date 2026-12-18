import Erdos749.Rank
import Erdos749.Ways

open Finset Real Filter Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Width.Blocks

variable {F G : Finset ℕ} {q t i : ℕ}

/-!
Product law of the digit marginals of the uniform distribution on F.
All weights are literal finite products; no probabilistic assumptions on F.
-/

def part (q i x : ℕ) := x / q^i % q
def lo (q i x : ℕ) := x % q^i
def hi (q i x : ℕ) := x / q^i

def law (F : Finset ℕ) (q i a : ℕ) := countAt F (part q i) a / (F.card:ℝ)
def weight (F : Finset ℕ) (q t x : ℕ) := ∏ i ∈ range t, law F q i (part q i x)
def mass (F : Finset ℕ) (q t : ℕ) (G : Finset ℕ) := ∑ x ∈ G, weight F q t x

lemma law_nn (F : Finset ℕ) (q i a : ℕ) : 0 ≤ law F q i a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma w_nn (F : Finset ℕ) (q t x : ℕ) : 0 ≤ weight F q t x :=
  prod_nonneg fun _ _ => law_nn _ _ _ _

lemma mass_nn (F : Finset ℕ) (q t : ℕ) (G : Finset ℕ) : 0 ≤ mass F q t G :=
  sum_nonneg fun _ _ => w_nn _ _ _ _

lemma card_pos_real (h : F.Nonempty) : 0 < (F.card:ℝ) :=
  by exact_mod_cast card_pos.mpr h

lemma w_pos {x : ℕ} (h : x ∈ F) (q t : ℕ) : 0 < weight F q t x :=
  prod_pos fun i _ => div_pos (occupancy_pos (part q i) h) (card_pos_real ⟨x,h⟩)

lemma mass_pos (h : F.Nonempty) (q t : ℕ) : 0 < mass F q t F :=
  sum_pos (fun _ hx => w_pos hx q t) h

lemma law_total (h : F.Nonempty) (hq : 0 < q) (i : ℕ) :
    ∑ a ∈ range q, law F q i a = 1 := by
  have he := sum_fiberwise_of_maps_to (s := F) (t := range q)
    (g := part q i) (fun x _ => mem_range.mpr (Nat.mod_lt _ hq)) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  unfold law
  rw [← Finset.sum_div]
  exact (div_eq_iff (card_pos_real h).ne').mpr (by rw [one_mul]; exact he)

lemma lo_next (q i x : ℕ) : lo q (i+1) x = lo q i x + q^i * part q i x := by
  have h := Nat.mod_add_div (x % (q^i*q)) (q^i)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at h
  unfold lo part
  rw [pow_succ,← h]

lemma lo_same {x y : ℕ} (h : lo q (i+1) x = lo q (i+1) y) :
    lo q i x = lo q i y ∧ part q i x = part q i y := by
  unfold lo at h
  rw [pow_succ] at h
  constructor
  · simpa only [lo,Nat.mod_mul_right_mod] using congrArg (· % q^i) h
  · simpa only [part,Nat.mod_mul_right_div_self] using congrArg (· / q^i) h

lemma part_low {x y : ℕ} (h : lo q t x = lo q t y) (hi : i < t) :
    part q i x = part q i y := by
  refine (lo_same (x := x) (y := y) ?_).2
  have hd : q^(i+1) ∣ q^t := pow_dvd_pow _ hi
  simpa only [lo,Nat.mod_mod_of_dvd _ hd] using congrArg (· % q^(i+1)) h

lemma w_next (hq : 0 < q) {x a : ℕ} (hx : x < q^t) (ha : a < q) :
    weight F q (t+1) (x+q^t*a) = weight F q t x * law F q t a := by
  have hq' := pow_pos hq t
  have hl : lo q t (x+q^t*a) = lo q t x := Nat.add_mul_mod_self_left _ _ _
  have hh : part q t (x+q^t*a) = a := by
    rw [part,Nat.add_mul_div_left _ _ hq', Nat.div_eq_of_lt hx, zero_add,Nat.mod_eq_of_lt ha]
  rw [weight,prod_range_succ,hh]
  exact congrArg (· * law F q t a) (prod_congr rfl fun i hi =>
    congrArg (law F q i) (part_low hl (mem_range.mp hi)))

lemma split_range (hq : 0 < q) (t : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (q^(t+1)), f x =
      ∑ y ∈ range (q^t), ∑ a ∈ range q, f (y+q^t*a) := by
  have hp := pow_pos hq t
  rw [← sum_product']
  symm
  refine sum_bij' (fun z _ => z.1+q^t*z.2) (fun x _ => (x%q^t,x/q^t)) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    have hu := Nat.mul_le_mul_left (q^t) (mem_range.mp h₂)
    rw [Nat.mul_succ] at hu
    exact mem_range.mpr (by rw [pow_succ]; have := mem_range.mp h₁; omega)
  · intro x hx
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),mem_range.mpr ?_⟩
    rw [Nat.div_lt_iff_lt_mul hp,← pow_succ']
    exact mem_range.mp hx
  · intro z hz
    have hy := mem_range.mp (mem_product.mp hz).1
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hy]
  · intro x _
    exact Nat.mod_add_div _ _

theorem mass_total (h : F.Nonempty) (hq : 0 < q) (t : ℕ) :
    mass F q t (range (q^t)) = 1 := by
  induction t with
  | zero => simp [mass,weight]
  | succ t ih =>
    rw [mass,split_range hq]
    refine Eq.trans ?_ ih
    refine sum_congr rfl fun y hy => ?_
    refine Eq.trans (sum_congr rfl fun a ha =>
      w_next (F := F) hq (mem_range.mp hy) (mem_range.mp ha)) ?_
    rw [← Finset.mul_sum,law_total h hq,mul_one]

lemma mass_le_one (h : F.Nonempty) (hq : 0 < q) (hg : G ⊆ range (q^t)) :
    mass F q t G ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg hg (fun _ _ _ => w_nn _ _ _ _)).trans_eq (mass_total h hq t)

end Erdos749.Width.Blocks
