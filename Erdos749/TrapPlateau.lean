import Erdos749.TrapThreshold

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
A finite wall tests the entire interval, although its templates
may occur much later. The same wall governs every translated
interval and every mixed cap simultaneously.
-/

def outside (M H x : ℕ) := x < M ∨ H ≤ x

def wall (D : Set ℕ) (M H : ℕ) :=
  ∀ T ⊆ range H, pattern (outside M H) T → hosts D T

lemma outside_room (M H : ℕ) : room (outside M H) := by
  intro i
  exact ⟨i+H,by omega,fun _ h _ => Or.inr (by omega)⟩

lemma enclosed (hf : F ⊆ range M) (H : ℕ) : oriented (outside M H) F := by
  intro x _ y _ z hz _ _ hh
  exact (hh (Or.inl (by have := mem_range.mp (hf hz); omega))).elim

lemma build_wall (hc : 4 ≤ c) (hf : F ⊆ range M) (hh : ∀ n, ways F F n ≤ c) (H : ℕ) :
    ∃ G : Finset ℕ, F ⊆ G ∧ (∀ n, ways G G n ≤ c) ∧ wall G M H := by
  obtain ⟨G,hg,hc',ht⟩ := Prepared.batch (outside_room M H) hc
    (F := F) ⟨enclosed hf _,hh⟩ (range H).powerset
  exact ⟨G,hg,hc'.cap,fun T h => ht _ (mem_powerset.mpr h)⟩

lemma wall.mono (hw : wall D M H) (hu : D ⊆ A) : wall A M H :=
  fun T ht hs => (hw T ht hs).mono hu

lemma wall.local (hw : wall D M H) (ht : T ⊆ Ico u (u+H)) (hp : pattern (outside M H) T) :
    hosts D T := by
  let V := T.image fun x => x-u
  have hh (x) (hx : x ∈ T) := mem_Ico.mp (ht hx)
  have hv : V ⊆ range H := by
    intro x h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (by have := hh a ha; omega)
  have hf : pattern (outside M H) V := by
    constructor <;> intro x hx y hy z hz hxy hyz <;>
      obtain ⟨x,hX,rfl⟩ := mem_image.mp hx <;>
      obtain ⟨y,hY,rfl⟩ := mem_image.mp hy <;>
      obtain ⟨z,hZ,rfl⟩ := mem_image.mp hz <;>
      have := hh _ hX <;> have := hh _ hY <;> have := hh _ hZ
    · have := hp.1 _ hX _ hY _ hZ (by omega) (by omega)
      omega
    · rw [show z-u-(x-u)=z-x by omega]
      exact hp.2 _ hX _ hY _ hZ (by omega) (by omega)
  obtain ⟨n,hn⟩ := hw _ hv hf
  refine ⟨n+u,?_⟩
  intro x hx
  obtain ⟨hl,hd⟩ := hn (x-u) (mem_image_of_mem _ hx)
  have := hh _ hx
  rw [show n+u-x=n-(x-u) by omega]
  exact ⟨by omega,hd⟩

lemma plateau (hm : 0 < M) (hu : 2^s*M ≤ H)
    (h : avoids (outside M H) (k+1) F) (hf : F ⊆ Ico a (a+2^s*M)) :
    F.card ≤ (s+M)^k := by
  induction k generalizing s a F with
  | zero => rw [pow_zero]; exact h.one
  | succ k ih =>
    by_cases hn : F.Nonempty
    · let x := F.min' hn
      have hx : x ∈ F := min'_mem _ _
      have hj : F ⊆ Ico x (x+2^s*M) := by
        intro y hy
        have ha : a ≤ x := (mem_Ico.mp (hf hx)).1
        have := (mem_Ico.mp (hf hy)).2
        exact mem_Ico.mpr ⟨min'_le _ _ hy,by omega⟩
      have hh (j : ℕ) (hl : j ∈ range s) : (band F x M j).card ≤ (s+M)^k := by
        have hjs := mem_range.mp hl
        have ht : 2^(j+1)*M ≤ H :=
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hjs)).trans hu
        have hl' : M ≤ 2^j*M := Nat.le_mul_of_pos_left _ (by positivity)
        refine (ih (le_trans ?_ ht) (h.reduce hx hm ?_) (band_in F x M j)).trans ?_
        · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
        · intro y h₁ h₂
          unfold outside
          omega
        · exact Nat.pow_le_pow_left (by omega) _
      calc
        _ ≤ M + ∑ j ∈ range s, (band F x M j).card := band_count hj
        _ ≤ M*(s+M)^k + ∑ _j ∈ range s, (s+M)^k :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (sum_le_sum hh)
        _ = _ := by rw [sum_const,card_range,smul_eq_mul]; ring
    · simp [not_nonempty_iff_eq_empty.mp hn]

end Erdos749.Trap
