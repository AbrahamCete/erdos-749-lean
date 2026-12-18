import Erdos749.TrapHost

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
A forbidden diameter is checked on triples, not on all pairs.
Consequently the base case at mixed cap one loses nothing. On an
allowed dyadic band, the least element extends *every* pattern.
-/

variable {U' : ℕ → Prop}

def band (F : Finset ℕ) (a M j : ℕ) :=
  F ∩ Ico (a+2^j*M) (a+2^(j+1)*M)

lemma band_count (hf : F ⊆ Ico a (a+2^s*M)) :
    F.card ≤ M + ∑ j ∈ range s, (band F a M j).card := by
  have hh (t : ℕ) : (F ∩ Ico a (a+2^t*M)).card ≤
      M + ∑ j ∈ range t, (band F a M j).card := by
    induction t with
    | zero =>
      simpa using card_le_card (inter_subset_right (s₁ := F) (s₂ := Ico a (a+M)))
    | succ t ih =>
      have he : F ∩ Ico a (a+2^(t+1)*M) ⊆
          (F ∩ Ico a (a+2^t*M)) ∪ band F a M t := by
        intro x hx
        obtain ⟨hu,hv⟩ := mem_inter.mp hx
        obtain ⟨hl,hh⟩ := mem_Ico.mp hv
        rcases lt_or_ge x (a+2^t*M) with h|h
        · exact mem_union_left _ (mem_inter.mpr ⟨hu,mem_Ico.mpr ⟨hl,h⟩⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hu,mem_Ico.mpr ⟨h,hh⟩⟩)
      rw [sum_range_succ,← add_assoc]
      exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_right ih _))
  simpa only [inter_eq_left.mpr hf] using hh s

def free (R : ℕ → Prop) (M : ℕ) (U' : ℕ → Prop) (s : ℕ) :=
  ∀ j < s, ¬U' j → ∀ y, 2^j*M ≤ y → y < 2^(j+1)*M → ¬R y

lemma band_in (F : Finset ℕ) (a M j : ℕ) :
    band F a M j ⊆ Ico (a+2^j*M) (a+2^j*M+2^j*M) := by
  rw [add_assoc,← two_mul,← mul_assoc,← pow_succ']
  exact inter_subset_right

lemma prepend (ht : pattern R T) (hf : T ⊆ band F a M j) (hm : 0 < M)
    (hu : ∀ y, 2^j*M ≤ y → y < 2^(j+1)*M → ¬R y) : pattern R (insert a T) := by
  have hp : 0 < 2^j*M := by positivity
  have hx (x) (h : x ∈ T) := mem_Ico.mp ((band_in F a M j) (hf h))
  have hh : ∀ x ∈ insert a T, ∀ y ∈ insert a T, ∀ z ∈ insert a T,
      x < y → y < z → x+z < 2*y ∧ ¬R (z-x) := by
    intro x h₁ y h₂ z h₃ hxy hyz
    have hl : a ≤ x := by
      rcases mem_insert.mp h₁ with rfl|h
      · exact le_rfl
      · have := hx _ h; omega
    have hy := (mem_insert.mp h₂).resolve_left (by omega)
    have hz := (mem_insert.mp h₃).resolve_left (by omega)
    rcases mem_insert.mp h₁ with rfl|h
    · have := hx _ hy
      have := hx _ hz
      have := mem_Ico.mp (mem_inter.mp (hf hz)).2
      exact ⟨by omega,hu _ (by omega) (by omega)⟩
    · exact ⟨ht.1 x h y hy z hz hxy hyz,ht.2 x h y hy z hz hxy hyz⟩
  exact ⟨fun _ h _ h' _ h'' h₁ h₂ => (hh _ h _ h' _ h'' h₁ h₂).1,
    fun _ h _ h' _ h'' h₁ h₂ => (hh _ h _ h' _ h'' h₁ h₂).2⟩

lemma avoids.reduce (h : avoids R (k+1) F) (ha : a ∈ F) (hm : 0 < M)
    (hu : ∀ y, 2^j*M ≤ y → y < 2^(j+1)*M → ¬R y) : avoids R k (band F a M j) := by
  intro T ht hh
  have h₁ : insert a T ⊆ F := insert_subset ha (ht.trans inter_subset_left)
  have hc := h _ h₁ (prepend hh ht hm hu)
  have h₂ : a ∉ T := by
    intro he
    have := (mem_Ico.mp (mem_inter.mp (ht he)).2).1
    have : 0 < 2^j*M := by positivity
    omega
  rw [card_insert_of_notMem h₂] at hc
  omega

lemma avoids.one (h : avoids R 1 F) : F.card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra he
  have hh : pattern R {x,y} := by
    unfold pattern falling clean
    constructor <;> intro i hi j hj k hk hij hjk <;>
      simp only [mem_insert,mem_singleton] at hi hj hk <;> omega
  have ht := h _ (insert_subset hx (singleton_subset_iff.mpr hy)) hh
  simp [he] at ht

end Erdos749.Trap
