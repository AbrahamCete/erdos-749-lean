import Erdos749.CascadeQuota

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! The two erasure budgets. A rarely overloaded signal is charged
to its upper endpoint. A heavy conditional moment is charged instead
to its lower endpoint, with a price summable over all larger shells. -/

variable {p k l e f t : ℕ} {R : Row p} {s : State} {X : Book}

def conditional (s : State) (R : Row p) (X : Book) (k l : ℕ) (v : Word) :=
  ∑ u ∈ X k, mass R X s.g (power s.w k l) k l (u,v)

def excessLinks (s : State) (R : Row p) (X : Book) (k l : ℕ) :=
  (pairs X k l).filter (fun x => s.g < freq R X k l x)

def badUpper (s : State) (R : Row p) (X : Book) (k l : ℕ) :=
  (excessLinks s R X k l).image Prod.fst

def badLower (s : State) (R : Row p) (X : Book) (e t k l : ℕ) :=
  (X l).filter (fun v => 2^((e+(t+24))*k) < conditional s R X k l v)

def Balance (s : State) (e f t k l : ℕ) :=
  e*l+(t+f+12)*k ≤ s.w k l * s.g

lemma upper_cost (hb : bill s R X k l ≤ 2^(e*(k+l)+(t+5)*k))
    (hw : Balance s e f t k l) :
    (badUpper s R X k l).card ≤ 2^((e-(f+6))*k) := by
  let T := excessLinks s R X k l
  let Z := power s.w k l
  have he : T.card * Z^s.g ≤ bill s R X k l := by
    calc
      _ = ∑ _x ∈ T, Z^s.g := by simp
      _ ≤ ∑ x ∈ T, mass R X s.g Z k l x := by
        refine sum_le_sum fun x hx => ?_
        have hh := (mem_filter.mp hx).2
        simp [mass,weight,min_eq_left (show s.g ≤ freq R X k l x - 1 by omega)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  apply le_trans card_image_le
  apply le_of_mul_le_mul_right _ (pow_pos (power_pos s.w k l) s.g)
  apply (he.trans hb).trans
  unfold power
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold Balance at hw
  rw [Nat.sub_mul]
  have h : e*k ≤ e*k-(f+6)*k+(f+6)*k := by omega
  nlinarith

lemma lower_cost (hb : bill s R X k l ≤ 2^(e*(k+l)+(t+5)*k)) :
    (badLower s R X e t k l).card * 2^(19*k) ≤ 2^(e*l) := by
  let T := badLower s R X e t k l
  have he : T.card * 2^((e+(t+24))*k) ≤ bill s R X k l := by
    rw [bill,pairs,sum_product,sum_comm]
    calc
      _ = ∑ _v ∈ T, 2^((e+(t+24))*k) := by simp
      _ ≤ ∑ v ∈ T, conditional s R X k l v := sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  apply le_of_mul_le_mul_right _ (show 0 < 2^((e+t+5)*k) by positivity)
  rw [mul_assoc,← pow_add,← pow_add,
    show 19*k+(e+t+5)*k = (e+(t+24))*k by ring,
    show e*l+(e+t+5)*k = e*(k+l)+(t+5)*k by ring]
  exact he.trans hb

namespace Level
variable (d : Level) {τ : Deal}

def UpCut (s : State) (R : Row p) (Y : Book) (k : ℕ) :=
  (Ico s.L k).biUnion fun l =>
    if d.c.Active k l then badUpper s R Y k l else ∅

def DownCut (s : State) (R : Row p) (Y : Book) (t l : ℕ) :=
  (Ico (l+1) (s.N+1)).biUnion fun k =>
    if d.c.Active k l then badLower s R Y d.R t k l else ∅

def trim (s : State) (R : Row p) (Y : Book) (t k : ℕ) :=
  Y k \ (d.UpCut s R Y k ∪ d.DownCut s R Y t k)

lemma trim_sub (s : State) (R : Row p) (Y : Book) (t k) : d.trim s R Y t k ⊆ Y k := sdiff_subset

lemma up_cost (hf : f+6 ≤ d.R) (hk : Period s k)
    (hw : ∀ k l, Mixed s k l → d.c.Active k l → Balance s d.R f t k l)
    (hb : ∀ k l, Mixed s k l → d.Within s R X t k l τ) :
    (d.UpCut s R (d.batch X τ) k).card ≤ 2^((d.R-(f+5))*k) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _l ∈ Ico s.L k, 2^((d.R-(f+6))*k) := by
      refine sum_le_sum fun l hl => ?_
      have hh : Mixed s k l := ⟨(mem_Ico.mp hl).1,(mem_Ico.mp hl).2,hk.2⟩
      split
      · next h => exact upper_cost (hb k l hh h) (hw k l hh h)
      · simp
    _ ≤ 2^k*2^((d.R-(f+6))*k) := by
      rw [sum_const,smul_eq_mul,Nat.card_Ico]
      exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans Nat.lt_two_pow_self.le)
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [show d.R-(f+5) = (d.R-(f+6))+1 by omega,add_mul,one_mul]
      omega

end Level

end Erdos749.Cascade
