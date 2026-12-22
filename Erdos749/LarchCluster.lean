import Erdos749.LarchSelect

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Larch
open Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Pay all earlier clusters as one bill. Inside a cluster, solving the
low congruence once leaves exactly a single target for the inner schedule. -/

variable {F G : Calendar} {o j : ℕ → ℕ} {S I : Set ℕ} {Q : ∀ a, CardAt C a}

def slots (S : Set ℕ) (n : ℕ) := (range (n+1)).filter (· ∈ S)

@[simp] lemma mem_slots : i ∈ slots S n ↔ i ≤ n ∧ i ∈ S := by
  simp [slots]

def cost (F : Calendar) (I : Set ℕ) (n t : ℕ) :=
  ∑ i ∈ slots I n, ways (F n) (lifted i (F i)) t

structure Split (I S : Set ℕ) (o j : ℕ → ℕ) : Prop where
  left : ∀ i, o i ≤ i
  gap : ∀ a, j a ≤ a/5000
  inner : ∀ n ∈ I, n-o n ∈ S
  cut : ∀ n ∈ I, ∀ i ∈ I, i ≤ n → i+j (o n) < o n ∨ o i = o n

lemma fragment (h : Split I S o j) (hn : n ∈ I) (ha : o n = a)
    (hi : i ∈ slots I n) (hl : ¬ i < a) : o i = a ∧ i-a ∈ slots S (n-a) := by
  obtain ⟨hi',hi⟩ := mem_slots.mp hi
  have he := h.cut _ hn _ hi hi'
  have he' : o i = a := by omega
  exact ⟨he',mem_slots.mpr ⟨by omega,he' ▸ h.inner _ hi⟩⟩

lemma suffix (h : Split I S o j) (hn : n ∈ I) (ha : o n = a) (ha' : 0 < a)
    (he : F = rollup G o Q)
    (hr : ∀ t, cost G S (n-a) t ≤ R) (t : ℕ) :
    (∑ i ∈ (slots I n).filter (fun i => ¬ i < a), ways (F n) (lifted i (F i)) t)
      ≤ C*R := by
  let P := (Q a).val
  let U := (slots I n).filter (fun i => ¬ i < a)
  have he' (i : ℕ) (hi : o i = a) : F i = Fjord.join P (G (i-a)) (fun _ => 0) := by
    rw [he,rollup,hi,ite_eq_right ha'.ne']
  have hu (i : ℕ) (hi : i ∈ U) : o i = a ∧ i-a ∈ slots S (n-a) :=
    fragment h hn ha (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have hx : Set.InjOn (fun i : ℕ => i-a) ↑U := by
    intro i hi k hk h'
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hk).2
    dsimp at h'
    omega
  let Z := Trellis.meet P P (t:Word a)
  let f (p : Word a) (u : ℕ) :=
    ways (G (n-a)) (lifted u (G u)) (residual t p (fun _ => 0) (fun _ => 0))
  calc
    _ ≤ ∑ i ∈ U, ∑ p ∈ Z, f p (i-a) := by
      apply sum_le_sum
      intro i hi
      have hh := h.left i
      rw [he' n ha,he' i (hu i hi).1]
      have ht : lifted i (Fjord.join P (G (i-a)) (fun _ => 0)) =
          Fjord.join P (lifted (i-a) (G (i-a))) (fun _ => 0) := by
        rw [← lifted_join,Nat.add_sub_of_le (by have := (hu i hi).1; omega)]
      rw [ht]
      exact join_ways ..
    _ ≤ ∑ _ ∈ Z, R := by
      rw [sum_comm]
      apply sum_le_sum
      intro p _
      rw [← sum_image hx]
      refine le_trans ?_ (hr (residual t p (fun _ => 0) (fun _ => 0)))
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro u h'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
      exact (hu i hi).2
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Q a).property.self _)

lemma cross_bill (h : Split I S o j) (hn : n ∈ I) (ha : o n = a) (ha' : 0 < a)
    (he : F = rollup G o Q) (hf : Valid H F)
    (hp : Bound (Q a).val (residues a (past F (range (a-j a)))) K) (t : ℕ) :
    (∑ i ∈ (slots I n).filter (· < a), ways (F n) (lifted i (F i)) t)
      ≤ 276*K := by
  have hr : Ready H a F := fun _ _ => hf _
  have hs : ∀ i ∈ range (a-j a), i < a :=
    fun i hi => (mem_range.mp hi).trans_le (Nat.sub_le ..)
  have hb : (slots I n).filter (· < a) ⊆ range (a-j a) := by
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    obtain ⟨hi',hi⟩ := mem_slots.mp hi
    have hc := h.cut _ hn _ hi hi'
    rw [ha] at hc
    have := h.left i
    exact mem_range.mpr (by omega)
  apply (hr.one hs _ hb (F n) t).trans
  have hn' : F n = Fjord.join (Q a).val (G (n-a)) (fun _ => 0) := by
    rw [he,rollup,ha,ite_eq_right ha'.ne']
  rw [hn',show 276*K=4*(69*K) by omega]
  exact Nat.mul_le_mul_left _ (crossing_low (fun _ => hr.span hs) hp ..)

lemma empty_prefix (h : Split I S o j) (hn : n ∈ I) (ha : o n = 0)
    (he : F = rollup G o Q) (t : ℕ) : cost F I n t ≤ cost G S n t := by
  have hu (i : ℕ) (hi : i ∈ slots I n) : F i = G i ∧ i ∈ slots S n := by
    obtain ⟨hi',hi⟩ := mem_slots.mp hi
    have := h.cut n hn i hi hi'
    have hz : o i = 0 := by omega
    exact ⟨by simp [he,rollup,hz],mem_slots.mpr ⟨hi',by simpa [hz] using h.inner i hi⟩⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show slots I n ⊆ slots S n from fun i hi => (hu i hi).2)
    (f:=fun i => ways (G n) (lifted i (G i)) t) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro i hi
  rw [(hu i hi).1,(hu n (mem_slots.mpr ⟨le_rfl,hn⟩)).1]

theorem attach_spec (h : Split I S o j) (hs : Supply C) (hD : 1 ≤ D) (hG : Valid D G) :
    ∃ F, (∃ Q : ∀ a, CardAt C a, F = rollup G o Q) ∧ Valid (C*D) F ∧ ∀ n ∈ I, ∀ R, (∀ t, cost G S (n-o n) t ≤ R) →
      ∀ t, cost F I n t ≤ 276*(C*reserve (C*D)*toll (o n) (j (o n))) + C*R := by
  obtain ⟨Q,hQ⟩ := select hs hD hG h.left h.gap
  have hf := rollup_valid hG hs.pos h.left Q
  refine ⟨_,⟨Q,rfl⟩,hf,fun n hn R hR t => ?_⟩
  rcases Nat.eq_zero_or_pos (o n) with ha|ha
  · rw [ha,Nat.sub_zero] at hR
    exact (empty_prefix h hn ha (Q:=Q) (G:=G) rfl t).trans
      ((hR _).trans ((Nat.le_mul_of_pos_left _ hs.pos).trans (Nat.le_add_left ..)))
  unfold cost
  rw [← sum_filter_add_sum_filter_not _ (· < o n)]
  exact Nat.add_le_add (cross_bill h hn rfl ha rfl hf (hQ _) t) (suffix h hn rfl ha rfl hR t)

theorem attach (h : Split I S o j) (hs : Supply C) (hD : 1 ≤ D) (hG : Valid D G) :
    ∃ F, Valid (C*D) F ∧ ∀ n ∈ I, ∀ R, (∀ t, cost G S (n-o n) t ≤ R) →
      ∀ t, cost F I n t ≤ 276*(C*reserve (C*D)*toll (o n) (j (o n))) + C*R := by
  obtain ⟨F,_,hF,hc⟩ := attach_spec h hs hD hG
  exact ⟨F,hF,hc⟩

end Erdos749.Larch
