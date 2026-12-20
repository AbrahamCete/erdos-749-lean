import Erdos749.HarborQuotaRun

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators Pointwise
variable {n l x Q C : ℕ} {b B η : ℝ} {k : ℕ → ℕ}

lemma allowance {G : ℕ → ℕ} (h : Tendsto G atTop atTop) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧ ∀ n, 68*k n ≤ G n := by
  let S (n : ℕ) := G '' Set.Ici n
  have he (n : ℕ) : (S n).Nonempty := ⟨_,n,Set.mem_Ici.mpr le_rfl,rfl⟩
  let L (n : ℕ) := sInf (S n)
  refine ⟨fun n => L n / 68, ?_, ?_, ?_⟩
  · intro i j hij
    apply Nat.div_le_div_right
    exact Nat.sInf_le (Set.image_mono (Set.Ici_subset_Ici.mpr hij) (Nat.sInf_mem (he j)))
  · apply tendsto_atTop.2
    intro u
    obtain ⟨m,hm⟩ := eventually_atTop.1 (h.eventually (eventually_ge_atTop (u*68)))
    filter_upwards [eventually_ge_atTop m] with i hi
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 68)).mpr
    apply le_csInf (he i)
    rintro _ ⟨n,hn,rfl⟩
    exact hm _ (hi.trans hn)
  · intro i
    exact (Nat.mul_div_le (L i) 68).trans (Nat.sInf_le (s := S i)
      ⟨_,Set.mem_Ici.mpr le_rfl,rfl⟩)

lemma variable_thin {F : State} {G : ℕ → ℕ} (hk : Monotone k)
    (hG : ∀ i, 68*k i ≤ G i)
    (h : ∀ i, (F i).card ≤ 2*k i*2^i) (hx : 0 < x) :
    preCount (pile F) x ≤ G x*√(x : ℝ) := by
  let n := Nat.log 4 x
  have he : x ≤ 4^(n+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hl : (2 : ℝ)^n ≤ √(x : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact_mod_cast (show 4^n ≤ x from Nat.pow_log_le_self _ hx.ne')
  have ho : (68:ℝ)*k x ≤ G x := by exact_mod_cast hG x
  apply (Nat.cast_le.mpr (prefix_card F x (n+1) he)).trans
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have hw : ∀ i < n+1, ((F i).card : ℝ) ≤ 2*k x*2^i := by
    intro i hi
    have hu := hk ((Nat.lt_succ_iff.mp hi).trans (Nat.log_le_self _ _))
    exact_mod_cast (h i).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
  have hh := budget_sum (by positivity) hw
  rw [pow_succ] at hh
  nlinarith [mul_le_mul_of_nonneg_right ho (sqrt_nonneg (x:ℝ))]

lemma two_high {j : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hj : Tendsto j atTop atTop) :
    Tendsto (fun n => min (k n) (j n)) atTop atTop := by
  apply tendsto_atTop.2
  intro u
  filter_upwards [hk.eventually (eventually_ge_atTop u),
    hj.eventually (eventually_ge_atTop u)] with i hi hi'
  exact le_min hi hi'

lemma local_small (Q C : ℕ) (hη : 0 < η) :
    ∀ᶠ n in atTop, localMiss Q C n ≤ η := by
  obtain ⟨l,hl⟩ := exists_nat_gt (4*C*(Q:ℝ)^2/η)
  filter_upwards [eventually_ge_atTop l, eventually_gt_atTop 0] with n hn hm
  have hw : (l:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  rw [localMiss, div_le_iff₀ (by positivity), mul_comm η]
  exact (div_le_iff₀ hη).mp (hl.le.trans hw)


theorem full {G : ℕ → ℕ} (h : Tendsto G atTop atTop) :
    ∃ A : Set ℕ, 1 ≤ (A+A).lowerDensity ∧ Pace A tempo ∧
      ∀ x : ℕ, 0 < x → preCount A x ≤ G x*√(x : ℝ) := by
  obtain ⟨Q,C,b,B,stock⟩ := Trellis.supply
  obtain ⟨j,hj,hj',hu⟩ := allowance h
  obtain ⟨M,hM,hk,hc⟩ := quota C B hj (hj'.eventually (eventually_gt_atTop 0))
  have hd := two_high hj' (allot_high hM)
  obtain ⟨F,hF,hl,hp⟩ := stages stock hk hc
  refine ⟨pile F,full_density ?_,hp,
    fun _ hx => variable_thin hk (fun i => (Nat.mul_le_mul_left _
      (min_le_left _ _)).trans (hu i)) hF hx⟩
  intro ε hε
  filter_upwards [hl, hd.eventually (local_small Q C hε)] with n hn he
  exact hn.trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem fixed {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Set ℕ) (D : ℝ), 0 < D ∧ 1-ε ≤ (A+A).lowerDensity ∧ Pace A tempo ∧
      ∀ x : ℕ, 0 < x → preCount A x ≤ D*√(x : ℝ) := by
  obtain ⟨Q,C,b,B,stock⟩ := Trellis.supply
  obtain ⟨M,hM,h⟩ := allot_cheap C B
  obtain ⟨j,hj,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (local_small Q C (show 0 < ε/17 by positivity))).exists
  have hc : ∀ᶠ n in atTop, Cheap B C j n := by
    filter_upwards [eventually_ge_atTop 100000000,
      (allot_high hM).eventually (eventually_ge_atTop j)] with n hn hu
    exact h n hn j hj hu
  obtain ⟨F,hF,hl,hp⟩ := stages (k := fun _ => j) stock monotone_const hc
  refine ⟨pile F,34*(2*j),by positivity,?_,hp,fun _ hx => thin (by positivity) ?_ hx⟩
  · rw [show 1-ε = 1-17*(ε/17) by ring]
    exact density (by positivity) (hl.mono (fun n hn =>
      hn.trans (mul_le_mul_of_nonneg_right he (by positivity))))
  · intro i
    exact_mod_cast hF i

end Erdos749.Harbor
