import Erdos749.LarchCluster

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Larch
open Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Each cluster level multiplies the cap by an absolute constant.
The reciprocal separation enters only *linearly*, not once per level. -/

variable {F G : Calendar} {o j V : ℕ → ℕ} {S I : Set ℕ}

structure Budget (C J : ℕ) : Prop where
  supply : Supply C
  large : 64 ≤ J
  step : ∀ d, 276*(C*reserve (C^(d+1))) + C*J^(d+1) ≤ J^(d+1+1)

theorem budget : ∃ C J, Budget C J := by
  obtain ⟨C,h⟩ := supply
  let L := 276*(C*reserve 1)
  let J := 64+C+(L+1)*C^5000
  refine ⟨C,J,h,le_trans (Nat.le_add_right ..) (Nat.le_add_right ..),?_⟩
  intro d
  have he : 276*(C*reserve (C^(d+1))) = L*(C^5000)^(d+1) := by
    unfold L reserve
    rw [mul_pow 128,← pow_mul,mul_comm (d+1),pow_mul,mul_one]
    simp only [mul_assoc]
  have h₁ : (C^5000)^(d+1) ≤ J^(d+1) := Nat.pow_le_pow_left
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans (Nat.le_add_left ..)) _
  have h₂ : L+C ≤ J := by
    have := Nat.le_mul_of_pos_right (L+1) (one_le_pow₀ h.pos : 1 ≤ C^5000)
    unfold J
    omega
  rw [he,pow_succ' _ (d+1)]
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₁) _).trans ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ h₂

structure Book (C J d : ℕ) (I : Set ℕ) (V : ℕ → ℕ) (F : Calendar) : Prop where
  valid : Valid (C^(d+1)) F
  charge : ∀ n ∈ I, ∀ t, cost F I n t ≤ J^(d+1+1)*V n

lemma start (h : Budget C J) (hV : 1 ≤ V 0) : ∃ F, Book C J 0 {0} V F := by
  obtain ⟨P⟩ := defaults h.supply
  let F : Calendar := fun n => if n = 0 then {0}
    else Fjord.join (P n).val {0} (fun _ => 0)
  have he : F 0 = {0} := by simp [F]
  refine ⟨F,fun n => ?_,fun n hn t => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [he,pow_one]
      exact atom h.supply.pos
    have h' := join_tile (σ:=fun _ => 0) (P n).property (atom (C:=1) le_rfl) hn
      (by intros; positivity)
    simp only [mul_one,add_zero] at h'
    simp [F,hn.ne']
    exact h'
  · obtain rfl : n = 0 := hn
    simp only [cost,slots,zero_add]
    refine le_trans ?_ ((pays_load (fun _ => {0}) 0 (fun _ => t)).trans
      (atom_load.trans (h.large.trans ((Nat.le_self_pow (by decide : (1+1:ℕ) ≠ 0) J).trans (Nat.le_mul_of_pos_right _ hV)))))
    simp [Fjord.charge,he]

lemma extend_spec (h : Budget C J) (hs : Split I S o j) (hv : Monotone V)
    (ht : ∀ n ∈ I, toll (o n) (j (o n)) ≤ V n) (hg : Book C J d S V G) :
    ∃ F, (∃ Q : ∀ a, CardAt C a, F = rollup G o Q) ∧ Book C J (d+1) I V F := by
  obtain ⟨F,hQ,hF,hc⟩ := attach_spec hs h.supply (one_le_pow₀ h.supply.pos) hg.valid
  rw [← pow_succ'] at hF
  refine ⟨F,hQ,hF,fun n hn t => ?_⟩
  apply (hc n hn (J^(d+1+1)*V (n-o n)) (hg.charge _ (hs.inner _ hn)) t).trans
  rw [← pow_succ']
  apply le_trans _ (Nat.mul_le_mul_right (V n) (h.step (d+1)))
  rw [add_mul,mul_assoc 276,mul_assoc C (J^(d+1+1))]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ht _ hn)))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hv (Nat.sub_le ..))))

lemma extend (h : Budget C J) (hs : Split I S o j) (hv : Monotone V)
    (ht : ∀ n ∈ I, toll (o n) (j (o n)) ≤ V n) (hg : Book C J d S V G) :
    ∃ F, Book C J (d+1) I V F := by
  obtain ⟨F,_,hF⟩ := extend_spec h hs hv ht hg
  exact ⟨F,hF⟩

end Erdos749.Larch
