import Erdos749.TrapPlateau

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {L : ℕ}

/-!
A geometric weight is more efficient than the power bound when
the mixed budget grows with the length of the window.
-/

theorem entropy (hm : 0 < M) (hu : 2^s*M ≤ H)
    (h : avoids (outside M H) (k+1) F) (hf : F ⊆ Ico a (a+2^s*M)) :
    (F.card:ℝ) ≤ M*16^k*(17/16:ℝ)^s := by
  induction k generalizing s a F with
  | zero =>
    have hh : (F.card:ℝ) ≤ M := by exact_mod_cast h.one.trans hm
    rw [pow_zero,mul_one]
    exact hh.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  | succ k ih =>
    by_cases hn : F.Nonempty
    · let x := F.min' hn
      have hx : x ∈ F := min'_mem _ _
      have hj : F ⊆ Ico x (x+2^s*M) := by
        intro y hy
        have ha : a ≤ x := (mem_Ico.mp (hf hx)).1
        have := (mem_Ico.mp (hf hy)).2
        exact mem_Ico.mpr ⟨min'_le _ _ hy,by omega⟩
      have hh (j : ℕ) (hl : j ∈ range s) :
          ((band F x M j).card:ℝ) ≤ M*16^k*(17/16:ℝ)^j := by
        have hjs := mem_range.mp hl
        have ht : 2^(j+1)*M ≤ H :=
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hjs)).trans hu
        have hl' : M ≤ 2^j*M := Nat.le_mul_of_pos_left _ (by positivity)
        refine ih (le_trans ?_ ht) (h.reduce hx hm ?_) (band_in F x M j)
        · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
        · intro y h₁ h₂
          unfold outside
          omega
      calc
        _ ≤ (M:ℝ) + ∑ j ∈ range s, ((band F x M j).card:ℝ) := by exact_mod_cast band_count hj
        _ ≤ (M:ℝ)*16^(k+1) + ∑ j ∈ range s, M*16^k*(17/16:ℝ)^j := by
          exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
            (sum_le_sum hh)
        _ = _ := by
          rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (17/16:ℝ) ≠ 1),pow_succ]
          ring
    · simp [not_nonempty_iff_eq_empty.mp hn]; positivity

def width (L : ℕ) := 2^(65*L)
def floorSize (L : ℕ) := 2^(11*L)
def reach (L : ℕ) := 2^(1024*L^2)

def testPattern (L : ℕ) (T : Finset ℕ) :=
  pattern (outside (2^L) (width L)) T

def book (L : ℕ) :=
  (powersetCard (L+2) (range (width L))).filter (testPattern L)

lemma pattern.subset (h : pattern R T) (hu : F ⊆ T) : pattern R F :=
  ⟨fun _ hx _ hy _ hz => h.1 _ (hu hx) _ (hu hy) _ (hu hz),
    fun _ hx _ hy _ hz => h.2 _ (hu hx) _ (hu hy) _ (hu hz)⟩

lemma inevitable (hf : F ⊆ range (width L)) (hh : floorSize L < F.card) :
    ∃ T ∈ book L, T ⊆ F := by
  by_contra! h
  have ha : avoids (outside (2^L) (width L)) (L+1) F := by
    intro T ht hp
    by_contra! hl
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show L+2 ≤ T.card from hl)
    have hm : U ∈ book L := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hu.trans (ht.trans hf),hc⟩,hp.subset hu⟩
    exact h _ hm (hu.trans ht)
  have he : 2^(64*L)*2^L = width L := by
    rw [← pow_add,width]
    congr 1
    omega
  have ht := entropy (a := 0) (by positivity : 0 < 2^L) he.le ha
    (by simpa [he] using hf)
  apply hh.not_ge
  have hr : (17/16:ℝ)^64 ≤ 2^6 := by norm_num
  have hu : (F.card:ℝ) ≤ 2^(11*L) := by
    push_cast at ht
    rw [pow_mul] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr L)
      (by positivity)).trans_eq ?_)
    rw [pow_mul,← mul_pow,← mul_pow]
    norm_num
  exact_mod_cast hu

end Erdos749.Trap
