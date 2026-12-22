import Erdos749.TorrentWeights

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Concentration on the abundant nonzero differences.  The weighted
bound retains the actual spectrum of any probe S on those differences,
not just its support size.
-/

def hot (F S : Finset ℕ) (k : ℝ) :=
  (diffs S).filter fun d => d ≠ 0 ∧ k < delta F d

def tail (F S : Finset ℕ) (k : ℝ) (f : ℕ → ℝ) :=
  ∑ d ∈ hot F S k, weight S f d ^ 2

def bill (δ k : ℝ) (A : Set ℕ) (H N : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :=
  max 0 ((pressure δ A H N / π - k) * totalMass S f - preCount A N * norm S f)

variable {k : ℝ} {f : ℕ → ℝ}

lemma hot_subset (hk : 0 ≤ k) : hot F S k ⊆ diffs F := by
  intro d hd
  have hh := hk.trans_lt (mem_filter.mp hd).2.2
  rw [delta,countAt,Nat.cast_pos,card_pos] at hh
  obtain ⟨p,hp⟩ := hh
  exact mem_image.mpr ⟨p,mem_filter.mp hp⟩

lemma offload (F : Finset ℕ) (hk : 0 ≤ k) (hf : ∀ i ∈ S, 0 ≤ f i) :
    gram F S f ≤ k * totalMass S f + F.card * norm S f +
      ∑ d ∈ hot F S k, weight S f d * delta F d := by
  rw [gram, ← weighted, ← weights]
  let diag := fun d : ℤ => if (0:ℤ)=d then (F.card:ℝ) * norm S f else 0
  have hn : 0 ≤ norm S f := sum_nonneg fun _ _ => sq_nonneg _
  have hu : ∑ d ∈ diffs S, diag d ≤ F.card * norm S f := by
    unfold diag
    rw [sum_ite_eq]
    split <;> first | exact le_rfl | positivity
  refine le_trans ?_ (add_le_add_left (add_le_add_right hu _) _)
  rw [hot,sum_filter,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  have hw := weight_nn hf d
  by_cases hz : d=0
  · subst d
    simp only [diag,ne_eq,not_true_eq_false,false_and,↓reduceIte,add_zero]
    rw [mul_comm (weight _ _ _)]
    exact (mul_le_mul (delta_le _ _) (weight_le _ _ _) hw (by positivity)).trans
      (le_add_of_nonneg_left (mul_nonneg hk hw))
  rw [show diag d = 0 by simp [diag,Ne.symm hz],add_zero]
  split
  · exact le_add_of_nonneg_left (mul_nonneg hk hw)
  next he =>
    rw [add_zero,mul_comm k]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt fun h => he ⟨hz,h⟩) hw

lemma bill_le (hd : 0 ≤ δ) (h : Coverage δ A H N)
    (hs : S ⊆ range H) (hk : 0 ≤ k) (hf : ∀ i ∈ S, 0 ≤ f i) :
    bill δ k A H N S f ≤
      ∑ d ∈ hot (box A N) S k, weight S f d * delta (box A N) d := by
  let F := box A N
  let U := hot F S k
  refine max_le (sum_nonneg fun d _ => mul_nonneg (weight_nn hf _) (delta_nn _ _)) ?_
  have he := (pressure_gram hd h hs hf).trans (offload F hk hf)
  change _ ≤ _ + (F.card:ℝ) * _ + ∑ d ∈ U, weight S f d * delta F d at he
  change _ - (F.card:ℝ) * _ ≤ _
  linarith only [he]

theorem weighted_tail (hd : 0 ≤ δ) (h : Coverage δ A H N)
    (hs : S ⊆ range H) (hk : 0 ≤ k) (hf : ∀ i ∈ S, 0 ≤ f i) :
    bill δ k A H N S f ^ 2 ≤ addEnergy (box A N) * tail (box A N) S k f := by
  let F := box A N
  let U := hot F S k
  have hh := bill_le hd h hs hk hf
  refine le_trans (pow_le_pow_left₀ (le_max_left _ _) hh 2) ?_
  refine (sum_mul_sq_le_sq_mul_sq U (weight S f) (delta F)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (hot_subset hk) (fun d _ _ => sq_nonneg _))
    (sum_nonneg fun d _ => sq_nonneg _)

lemma tail_le (F : Finset ℕ) (k : ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    tail F S k f ≤ (hot F S k).card * norm S f ^ 2 := by
  rw [tail, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun d _ => pow_le_pow_left₀ (weight_nn hf _) (weight_le _ _ _) _

theorem certificate (hd : 0 ≤ δ) (h : Coverage δ A H N) (hs : S ⊆ range H)
    (hk : 0 ≤ k) (hc : BoundedRep (box A N) B) :
    max 0 ((pressure δ A H N / π - k) * S.card - preCount A N) ^ 2 ≤
      B * preCount A N ^ 2 * (hot (box A N) S k).card := by
  have hB : 0 ≤ B := (Nat.cast_nonneg _).trans (hc 0)
  by_cases hz : S.card = 0
  · simp only [hz,Nat.cast_zero,mul_zero,zero_sub,max_eq_left (neg_nonpos.mpr (preCount_nn A N)), zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hf (i : ℕ) (_ : i ∈ S) : 0 ≤ (1:ℝ) := zero_le_one
  have ht := (weighted_tail hd h hs hk hf).trans
    (mul_le_mul (addEnergy_le hc) (tail_le _ _ hf)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have he : bill δ k A H N S (fun _ => 1) =
      max 0 ((pressure δ A H N / π - k) * S.card - preCount A N) * S.card := by
    rw [bill,max_mul_of_nonneg _ _ (by positivity : 0 ≤ (S.card:ℝ))]
    simp only [totalMass,norm, sum_const, one_pow, nsmul_eq_mul, mul_one,zero_mul]
    ring_nf
  rw [he,mul_pow] at ht
  simp only [norm, one_pow, sum_const, nsmul_eq_mul,mul_one] at ht
  apply le_of_mul_le_mul_right _ (show 0 < (S.card:ℝ)^2 by positivity)
  rw [mul_assoc (B * _)]
  exact ht

end Erdos749.Torrent
