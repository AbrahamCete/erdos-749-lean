import Erdos749.ScreeLedger

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

def possible (F : Finset ℕ) (i m : ℕ) :=
  ∃ (p : ℕ → ℕ) (Y : Finset ℕ), Stencil F p Y ∧ Y.card ≤ 4^i ∧ (F.image p).card = m

lemma candidate (F : Finset ℕ) (i : ℕ) : ∃ m, possible F i m := by
  refine ⟨_,id,∅,?_,by simp,rfl⟩
  intro x _ y _ h he;exact False.elim (h.ne he)

/-- Least number of labels for any map whose positive within-label
differences fit a budget of 4^i. No uniformity across i or F. -/
def labels (F : Finset ℕ) (i : ℕ) := Nat.find (candidate F i)

lemma labels_spec (F : Finset ℕ) (i : ℕ) : possible F i (labels F i) :=
  Nat.find_spec (candidate F i)

lemma labels_pos (hf : F.Nonempty) (i : ℕ) : 0 < labels F i := by
  obtain ⟨p,-,-,-,he⟩ := labels_spec F i
  exact he ▸ card_pos.mpr (hf.image _)

lemma labels_le {p : ℕ → ℕ} (h : Stencil F p S) (hs : S.card ≤ 4^i) :
    labels F i ≤ (F.image p).card :=
  Nat.find_min' (candidate F i) ⟨p,S,h,hs,rfl⟩

lemma free_iff : Free F n 2 d i ↔ 2^(n-i+d) < labels F i := by
  have he : 2^(2*i) = 4^i := by rw [pow_mul];rfl
  constructor
  · intro h
    obtain ⟨p,Y,hp,hY,hl⟩ := labels_spec F i
    rw [← hl];exact h p Y hp (hY.trans_eq he.symm)
  · intro h p Y hp hY
    exact h.trans_le (labels_le hp (hY.trans_eq he))

def yield (F : Finset ℕ) (i : ℕ) : ℝ := F.card / ((labels F i:ℝ)*2^i)

def fee (F : Finset ℕ) (i : ℕ) := (1:ℝ)/2^i + 2*2^i/(F.card:ℝ)

/-- The capacity excesses form a square-summable profile. This is
uniform over the horizon, not just over a preselected list of tests. -/
theorem reserve (hf : F.Nonempty) (hc : height F ≤ C) (I : Finset ℕ) :
    ∑ i ∈ I, (max 0 (yield F i - fee F i))^2 ≤
      6 * (((C-2:ℕ):ℝ) + 1/F.card) := by
  choose p Y hp hY he using fun i => labels_spec F i
  have h : Family F I p := fun i _ => ⟨_,hp i,hY i⟩
  refine le_trans (le_of_eq ?_) (discounted hf hc h)
  refine sum_congr rfl fun i _ => ?_
  unfold pressure ratio yield fee
  rw [he i,sub_div,div_div,sub_add_eq_sub_sub]

theorem uncut (hf : F.Nonempty) (hc : height F ≤ C) (I : Finset ℕ) :
    ∑ i ∈ I, (yield F i - 1/2^i)^2 ≤ 6 * ((C-1:ℕ):ℝ) := by
  choose p Y hp hY he using fun i => labels_spec F i
  have h : Family F I p := fun i _ => ⟨_,hp i,hY i⟩
  refine le_trans (le_of_eq ?_) (ledger hf hc h)
  refine sum_congr rfl fun i _ => ?_
  unfold ratio yield
  rw [he i,sub_div,div_div]

end Erdos749.Scree
