import Erdos749.SpurExamples

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

open Larch Fjord

lemma tied {F : Calendar} (hs : Seams F (marksAt d) (C^d)) (hv : Valid D F) (m : ℕ) :
    Anchored (rowAt F) (forestAt d m) 10005 (C*d) := by
  intro n hn t ht htn
  obtain ⟨i,_,hi,rfl⟩ := forest_membership.mp hn
  obtain ⟨l,_,hl,rfl⟩ := forest_membership.mp ht
  obtain ⟨j,hj,hg,he⟩ := hs i hi l hl (by omega)
  refine ⟨i+4-j,by omega,by omega,by omega,?_⟩
  simp only [rowAt,Nat.add_sub_cancel]
  intro ho
  have hh := ho.residues (raw_range (hv i))
  rw [Nat.sub_sub_self (by omega : j ≤ i+4),pow_add,mul_comm (2^j),pow_mul] at hh
  exact hh.not_ge ((residue_lift _ (by omega : j ≤ i)).trans
    (he.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le d))))

/-- Lower example on actual integer shells. Every counted window is
covered even by its own row, not just by the whole infinite set. -/
structure Realized (A : Set ℕ) (X : ℕ → Finset ℕ) (I : Finset ℕ) : Prop where
  inside : ∀ n ∈ I, X n ⊆ box A (4^n)
  size : ∀ n ∈ I, Peaks (X n) n 2
  full : ∀ n ∈ I, Larch.Full (X n : Set ℕ) (n-4)

lemma realizes {F : Calendar} (hv : Valid D F) (d m : ℕ) :
    Realized (shore F (marksAt d)) (rowAt F) (forestAt d m) := by
  constructor
  · intro n hn x hx
    obtain ⟨i,_,hi,rfl⟩ := forest_membership.mp hn
    simp only [rowAt,Nat.add_sub_cancel] at hx
    exact mem_box.mpr ⟨mem_range.mp (raw_range (hv i) hx),i,hi,hx⟩
  · intro n hn
    obtain ⟨i,_,_,rfl⟩ := forest_membership.mp hn
    simpa only [rowAt,Nat.add_sub_cancel] using raw_peak (hv i)
  · intro n hn
    obtain ⟨i,_,_,rfl⟩ := forest_membership.mp hn
    simpa only [rowAt,Nat.add_sub_cancel] using raw_full (hv i)

/-- The power of log-log in the forest bound cannot be made
sublogarithmic in the cap, even with one global set and a fixed
absolute alignment ratio. -/
theorem match_order :
    ∃ B C : ℕ, 2 ≤ B ∧ ∀ d : ℕ, ∃ (A : Set ℕ) (X : ℕ → Finset ℕ),
      (∀ t, sumRep A t ≤ B^(d+1)) ∧ ∀ m : ℕ,
        m^d ≤ (forestAt d m).card ∧ Span (forestAt d m) (2^(d*(m+1))) ∧
        Realized A X (forestAt d m) ∧ Anchored X (forestAt d m) 10005 (C*d) := by
  obtain ⟨C,K,h⟩ := Larch.budget
  let B := K*(512*10001*K)
  have hk := h.large
  have hb : 2 ≤ B := le_trans (show 2 ≤ K by omega) (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨B,C,hb,fun d => ?_⟩
  obtain ⟨F,hF,hs⟩ := books h d
  refine ⟨shore F (marksAt d),rowAt F,fun t => (hF.point monotone_const t).trans ?_,
    fun m => ⟨forest_size ..,forest_span d m,realizes hF.valid d m,tied hs hF.valid m⟩⟩
  have hh : 512*10001*K ≤ (512*10001*K)^(d+1) := Nat.le_self_pow (by omega) _
  rw [show B=K*(512*10001*K) from rfl, mul_pow]
  exact le_trans (le_of_eq (by rw [pow_succ _ (d+1)];ring)) (Nat.mul_le_mul_left _ hh)

end Erdos749.Spur
