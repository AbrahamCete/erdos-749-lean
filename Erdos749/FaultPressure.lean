import Erdos749.FaultTower

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {P X Y : Finset ℕ} {f g : ℕ → ℕ} {W : Tower F}

def cost (W : Tower F) (C i j x : ℕ) :=
  if grade W j x = grade W i x then bits W i x - toll C j else 0

def noise (W : Tower F) (C i x : ℕ) := (range (i+1)).sup fun j => cost W C i j x

lemma overshoot (m p : ℕ) : 2^p*(2^(Nat.log 2 m-p)-1) ≤ m := by
  by_cases hm : m = 0
  · simp [hm]
  rcases le_total p (Nat.log 2 m) with h|h
  · refine (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans ?_
    rw [← pow_add,Nat.add_sub_of_le h]
    exact Nat.pow_log_le_self _ hm
  rw [Nat.sub_eq_zero_of_le h,pow_zero,Nat.sub_self,mul_zero]
  exact Nat.zero_le _

lemma fibre_cost (h : height F ≤ C) (W : Tower F) (hj : j ≤ i) (a : ℕ) :
    ∑ x ∈ F.filter (fun y => W.read i y = a), (2^cost W C i j x-1) ≤
      (F.filter (fun y => W.read i y = a)).card := by
  let P := F.filter fun y => W.read i y = a
  let X := P.filter fun x => grade W j x = grade W i x
  have he (x : ℕ) (hx : x ∈ P) : cell W i x = P := by
    have hh := (mem_filter.mp hx).2
    rw [cell,row,hh]
  have hx : X.card ≤ 2^toll C j := by
    refine toll_quote h (P:=P) (filter_subset ..) W j (filter_subset ..) ?_
    intro x hX
    obtain ⟨hp,hh⟩ := mem_filter.mp hX
    obtain ⟨hf,ha⟩ := mem_filter.mp hp
    change rank (row (F.filter (fun y => W.read i y = a)) (W.read j) x) = _
    rw [child_eq W hj hf ha,← show grade W j x = rank (cell W j x) from rfl,hh,grade,he x hp]
  change ∑ x ∈ P, _ ≤ P.card
  simp only [cost,apply_ite (fun a : ℕ => 2^a-1),pow_zero,Nat.sub_self,← sum_filter]
  change ∑ x ∈ X, _ ≤ _
  refine (sum_le_card_nsmul X _ (2^(Nat.log 2 P.card-toll C j)-1) ?_).trans ?_
  · intro x hx'
    rw [bits,volume,he x (mem_filter.mp hx').1]
  rw [smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hx).trans (overshoot ..)

/-- An uncharged scale transition pays for itself in aggregate. -/
theorem total_cost (h : height F ≤ C) (W : Tower F) (hj : j ≤ i) :
    ∑ x ∈ F, (2^cost W C i j x-1) ≤ F.card := by
  have hg : ∀ x ∈ F, W.read i x ∈ F.image (W.read i) :=
    fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hg, card_eq_sum_card_image (W.read i) F]
  exact sum_le_sum fun a _ => fibre_cost h W hj a

lemma growth (h : height F ≤ C) (W : Tower F) (i : ℕ) :
    ∑ x ∈ F, (2^noise W C i x-1) ≤ (i+1)*F.card := by
  refine le_trans (sum_le_sum (g:=fun x => ∑ j ∈ range (i+1),
    (2^cost W C i j x-1)) ?_) ?_
  · intro x _
    obtain ⟨j,hj,he⟩ := exists_mem_eq_sup (range (i+1)) (nonempty_range_iff.mpr (by omega))
      (fun j => cost W C i j x)
    rw [noise,he]
    exact single_le_sum (f:=fun a => 2^cost W C i a x-1) (fun _ _ => Nat.zero_le _) hj
  rw [sum_comm]
  exact (sum_le_card_nsmul _ _ _ (fun j hj => total_cost h W (Nat.le_of_lt_succ
    (mem_range.mp hj)))).trans_eq (by rw [card_range,smul_eq_mul])

lemma total_noise (h : height F ≤ C) (W : Tower F) (i : ℕ) :
    ∑ x ∈ F, noise W C i x ≤ (i+1)*F.card := by
  refine le_trans (sum_le_sum ?_) (growth h W i)
  intro x _
  have : noise W C i x < 2^noise W C i x := Nat.lt_two_pow_self
  omega

lemma one_step (W : Tower F) (hji : j ≤ i) (he : grade W j x = grade W i x) (C : ℕ) :
    bits W i x ≤ toll C j + noise W C i x := by
  have hh : cost W C i j x ≤ noise W C i x :=
    le_sup (f:=fun a => cost W C i a x)
      (mem_range.mpr (Nat.lt_succ_of_le hji))
  rw [cost,ite_eq_left he] at hh
  omega

end Erdos749.Fault
