import Erdos749.InletCrest

/-! The same menu is used at two different prices: deep inside the
next range, a much smaller high window permits exponential tilting. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

variable {r s : ZMod P}

variable {F : ℕ → Finset (ZMod P)}
open Erdos749.Trellis
open Erdos749.Beacon Real
variable {b B : ℝ} {M : Finset (Finset (ZMod P))}

variable {R C J : ℕ}

omit [NeZero K] in
lemma synchronized {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → Finset (ZMod P)}
    (hm : Meter m f M b B) (hb : 0 < b) (w : ℕ) (X Y : Finset ℕ) (K : ℕ)
    (a : ZMod P × ZMod P) (hM : ∀ i : ZMod K, trayLow Y a i ∈ M) (j : ℕ → ℕ) :
    ∃ η : ℕ → Ω, ∀ t < w, ∀ i < 3,
      ∑ x ∈ board X P K t,
        debit m B (gathered Y K a t i x) (f (η x)) t (quote (j t)) ≤
          b * log (↑(w*3 : ℕ)) := by
  let Q := Fin w × Fin 3
  let u (x : ℕ) (q : Q) :=
    if x ∈ board X P K q.1 then quote (j q.1) else (0:ℝ)
  obtain ⟨η,hη⟩ := hm.sync hb
    (fun x (q : Q) => gathered Y K a q.1 q.2 x)
    (fun _ q => (q.1.val:ZMod P)) u
    (fun _ _ => by unfold u; split <;> first | exact quote_pos _ | exact le_rfl)
    (fun _ _ _ => hM _)
  refine ⟨η,?_⟩
  intro t ht i hi
  let q : Q := (⟨t,ht⟩,⟨i,hi⟩)
  have he : Fintype.card Q = w*3 := by simp [Q]
  rw [← he]
  apply le_trans _ (hη w q)
  have hs : board X P K t ⊆ range w := by
    intro x hx
    have hu := (mem_Icc.mp (mem_inter.mp hx).2).2
    exact mem_range.mpr (hu.trans_lt ((Nat.div_le_self ..).trans_lt ht))
  rw [← sum_subset hs (f:=fun x =>
    debit m B (gathered Y K a t i x) (f (η x)) t (u x q))
    (fun x _ hx => by simp [u,q,hx])]
  exact sum_le_sum fun x hx => by simp [u,q,hx]

omit [NeZero K] in
lemma rebate_sum (hB : 0 < B) (hvol : #(board X P K t) * 2^j ≤ m * 2^n)
    (hD : ∀ x, demand m (gathered Y K a t i x) ≤ 1/(2:ℝ)^n) :
    ∑ x ∈ board X P K t,
      (exp (quote j)-1)*(B*demand m (gathered Y K a t i x)) ≤ B*m := by
  calc
    _ ≤ ∑ _ ∈ board X P K t, (2:ℝ)^j*(B*(1/(2:ℝ)^n)) := by
      rw [quote_exp]
      apply sum_le_sum
      intro x _
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (hD x) hB.le)
        (mul_nonneg hB.le (demand_pos ..).le) (by positivity)
    _ = (#(board X P K t) * (2:ℝ)^j) * (B*(1/2^n)) := by
      rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ (m * (2:ℝ)^n) * (B*(1/2^n)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hvol) (by positivity)
    _ = _ := by field_simp


omit [NeZero K] in
lemma charge (hb : 0 < b) (hB : 0 < B) (hc : 10*(b+B) ≤ c)
    (hw : 0 < w) (hl : w ≤ 2^(3*m)) (hm : 2 ≤ m)
    (hvol : #(board X P K t)*2^j ≤ m*2^n)
    (hD : ∀ x, demand m (gathered Y K a t i x) ≤ 1/(2:ℝ)^n)
    (hh : ∑ x ∈ board X P K t, debit m B (gathered Y K a t i x) (F x) t (quote j)
      ≤ b*log (↑(w*3 : ℕ))) :
    j * Inlet.rate X Y K a F t i ≤ c*m := by
  have ht := rebate_sum hB hvol hD
  have he := hh.trans (mul_le_mul_of_nonneg_left (meter_log hw hl hm) hb.le)
  unfold Beacon.debit at he
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum] at he
  let r := Inlet.rate X Y K a F t i
  have hr : quote j * r ≤ b*(4*m)+B*m := by unfold r Inlet.rate; linarith
  have hq := mul_le_mul_of_nonneg_right (quote_ge j) (Nat.cast_nonneg (α:=ℝ) r)
  have hc' := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) m)
  have hy : (j:ℝ)*r ≤ (c:ℝ)*m := by
    nlinarith [mul_nonneg hB.le (Nat.cast_nonneg (α:=ℝ) m),
      mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) m)]
  exact_mod_cast hy

end Erdos749.Basin
