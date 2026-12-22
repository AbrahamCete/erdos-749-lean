import Erdos749.LarchWindow

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Larch
open Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! A positive, global fixed-cap statement. Full shells are counted
inside *every* terminal power window, not only along one subsequence. -/

variable {A : Set ℕ}

def Rich (A : Set ℕ) (d r : ℕ) :=
  ∀ n m : ℕ, d*(m+r+1)+r+2 ≤ band n → (m*2^r)^d ≤ (complete A r n).card

lemma one_peak (hn : 0 < (complete A r n).card) :
    ∃ a ≤ n, n*2^r ≤ a*2^r + 2*n ∧ Full A a := by
  obtain ⟨a,ha⟩ := card_pos.mp hn
  obtain ⟨hl,ht,hf⟩ := mem_filter.mp ha
  exact ⟨a,Nat.le_of_lt_succ (mem_range.mp hl),ht,hf⟩

lemma grow (ha : a ≤ n) (hm : n*2^r ≤ a*2^r + 2*n) (hf : Full A a)
    (hn : 2*2^r ≤ n) (hl : 4^(n+3) ≤ N) (hu : N < 4^(n+4)) :
    N^(2^r-3) ≤ (box A N).card^(2*2^r) := by
  have hc := hf.volume ((Nat.pow_le_pow_right (by decide)
    (by omega : a+3 ≤ n+3)).trans hl)
  have he : (n+4)*(2^r-3) ≤ (a+2)*2^r := by
    rcases le_total 3 (2^r) with hr|hr
    · rw [Nat.mul_sub,add_mul,add_mul,add_mul]
      omega
    rw [Nat.sub_eq_zero_of_le hr,mul_zero]
    exact Nat.zero_le _
  calc
    _ ≤ (4^(n+4))^(2^r-3) := Nat.pow_le_pow_left hu.le _
    _ ≤ 4^((a+2)*2^r) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) he
    _ = (2^(a+2))^(2*2^r) := by
      rw [show (4:ℕ)=2^2 by rfl,← pow_mul,← pow_mul]
      congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_left hc _

lemma Rich.size (h : Rich A d r) :
    ∀ᶠ N in atTop, N^(2^r-3) ≤ (box A N).card^(2*2^r) := by
  let k := d*(1+r+1)+r+2
  filter_upwards [eventually_ge_atTop (4^(2^k+3))] with N hN
  let n := Nat.log 4 N - 3
  have hn := Nat.le_log_of_pow_le (by decide : 1 < 4) hN
  have hk : 2^k ≤ n := by unfold n; omega
  have h₁ : k ≤ band n := Nat.le_log_of_pow_le (by decide) hk
  obtain ⟨a,ha,hm,hf⟩ := one_peak
    ((show 0 < (1*2^r)^d by positivity).trans_le (h n 1 h₁))
  apply grow ha hm hf
  · rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide) (by unfold k; omega : r+1 ≤ k)).trans hk
  · have he : n+3 = Nat.log 4 N := Nat.sub_add_cancel ((Nat.le_add_left ..).trans hn)
    rw [he]; exact Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) hN))
  · have he : n+3 = Nat.log 4 N := Nat.sub_add_cancel ((Nat.le_add_left ..).trans hn)
    rw [show n+4 = Nat.log 4 N + 1 by rw [← he]]
    exact Nat.lt_pow_succ_log_self (by decide) _

def bandMass (A : Set ℕ) (r n : ℕ) :=
  ∑ t ∈ (box (A+A) (4^(n+3))).filter (fun t =>
    n*2^r ≤ Nat.log 4 t * 2^r + 2*n), 1 / ((t:ℝ)+1)

lemma shell_mass (i : ℕ) : (3:ℝ)/4 ≤ ∑ t ∈ Fjord.shell i, 1 / ((t:ℝ)+1) := by
  have he : (Fjord.shell i).card = 3*4^i := by
    rw [Fjord.shell,Nat.card_Ico,pow_succ]; omega
  calc
    _ = ∑ _ ∈ Fjord.shell i, (1:ℝ) / 4^(i+1) := by
      rw [sum_const,nsmul_eq_mul,he]
      push_cast
      rw [pow_succ]
      field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro t ht
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (show t+1 ≤ 4^(i+1) from (mem_Ico.mp ht).2))

lemma mass_lower (A : Set ℕ) (r n : ℕ) :
    (complete A r n).card * ((3:ℝ)/4) ≤ bandMass A r n := by
  let I := complete A r n
  let S (i : ℕ) := Fjord.shell (i+2)
  have hd : (↑I : Set ℕ).PairwiseDisjoint S := by
    apply pairwiseDisjoint_iff.mpr
    intro i _ l _ h
    obtain ⟨x,hx⟩ := h
    obtain ⟨hi,hl⟩ := mem_inter.mp hx
    exact Nat.add_right_cancel ((shell_index hi).symm.trans (shell_index hl))
  calc
    _ = ∑ _ ∈ I, (3:ℝ)/4 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ I, ∑ t ∈ S i, 1 / ((t:ℝ)+1) := sum_le_sum (fun _ _ => shell_mass _)
    _ ≤ _ := by
      rw [← sum_biUnion hd]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      obtain ⟨hi,hm,hf⟩ := mem_filter.mp hi
      have hi' := mem_range.mp hi
      refine mem_filter.mpr ⟨mem_box.mpr ⟨?_,hf _ ht⟩,?_⟩
      · exact (mem_Ico.mp ht).2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [shell_index ht]
      exact hm.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _)

lemma Rich.income (h : Rich A d r) (hk : d*(m+r+1)+r+2 ≤ band n) :
    (↑((m*2^r)^d : ℕ) : ℝ) * (3/4) ≤ bandMass A r n :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast h n m hk) (by norm_num)).trans
    (mass_lower A r n)

/-- An absolute base B. Raising the degree of the peak count consumes
a factor B; refining the power window by a factor two only doubles the cap. -/
theorem fixed :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ d r : ℕ, 1 ≤ r → ∃ A : Set ℕ,
      (∀ t, sumRep A t ≤ B^(d+1)*2^r) ∧ Rich A d r ∧
      (∀ᶠ N in atTop, N^(2^r-3) ≤ (box A N).card^(2*2^r)) ∧
      ∀ n m : ℕ, d*(m+r+1)+r+2 ≤ band n →
        (↑((m*2^r)^d : ℕ) : ℝ) * (3/4) ≤ bandMass A r n := by
  obtain ⟨C,J,h⟩ := budget
  let L := 512*10001*J^2
  let B := L*J
  have hj := h.large
  have hp : 2 ≤ L := by
    have := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) J
    unfold L; omega
  have hb : 2 ≤ B := hp.trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨B,hb,fun d r hr => ?_⟩
  obtain ⟨A,hc,hf⟩ := grid (f:=fun _ => r) h monotone_const (d+1)
  have he : Rich A d r := fun _ _ hk => window hr hk hf
  refine ⟨A,fun t => (hc t).trans ?_,he,he.size,fun _ _ hk => he.income hk⟩
  calc
    _ = L * J^(d+1) * 2^r := by unfold L fee; ring
    _ ≤ _ := by
      unfold B
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))

end Erdos749.Larch
