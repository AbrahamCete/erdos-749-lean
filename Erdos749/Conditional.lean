import Erdos749.Marginals

open Finset Real Filter Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Width.Blocks

variable {F G : Finset ℕ} {q t i : ℕ}

/-!
A one-digit likelihood ratio. Its average is bounded by the effective
width of the cut before this digit. The key step is that within one
prefix cell distinct points have distinct high parts.
-/

def cell (F : Finset ℕ) (q i x : ℕ) := F.filter fun y => lo q (i+1) y = lo q (i+1) x

def densityRatio (F : Finset ℕ) (q i x : ℕ) :=
  occupancy F (lo q (i+1)) x / (occupancy F (lo q i) x * occupancy F (part q i) x)

def information (F : Finset ℕ) (q i : ℕ) :=
  ∑ x ∈ F, 1 / (occupancy F (hi q i) x * occupancy F (lo q i) x)

lemma ratio_pos {x : ℕ} (hx : x ∈ F) (q i : ℕ) : 0 < densityRatio F q i x :=
  div_pos (occupancy_pos _ hx) (mul_pos (occupancy_pos _ hx) (occupancy_pos _ hx))

lemma info_pos (h : F.Nonempty) (q i : ℕ) : 0 < information F q i :=
  sum_pos (fun _ hx => one_div_pos.mpr (mul_pos (occupancy_pos _ hx)
    (occupancy_pos _ hx))) h

lemma info_base (F : Finset ℕ) (s i : ℕ) :
    information F (4^s) i = effective F (s*i) := by
  have h₁ : hi (4^s) i = quotient (s*i) := by funext x; rw [hi,quotient,pow_mul]
  have h₂ : lo (4^s) i = residue (s*i) := by funext x; rw [lo,residue,pow_mul]
  rw [information,h₁,h₂]
  rfl

lemma occ_boole (F : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) :
    occupancy F f x = ∑ z ∈ F, if f z = f x then (1:ℝ) else 0 := by
  rw [sum_boole]
  rfl

lemma cell_unique {x y z : ℕ} (hy : y ∈ cell F q i x) (hz : z ∈ cell F q i x)
    (he : hi q i y = hi q i z) : y = z := by
  have hh := lo_same ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  unfold lo at hh
  unfold hi at he
  rw [← Nat.mod_add_div y (q^i),← Nat.mod_add_div z (q^i),he,hh.1]

lemma cell_sum (F : Finset ℕ) (q i x : ℕ) :
    ∑ y ∈ cell F q i x, occupancy F (hi q i) y ≤ occupancy F (part q i) x := by
  simp_rw [occ_boole]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [sum_boole]
  by_cases he : part q i z = part q i x
  · rw [ite_eq_left he]
    rw [Nat.cast_le_one]
    apply card_le_one.mpr
    intro y hy w hw
    obtain ⟨hy,he₁⟩ := mem_filter.mp hy
    obtain ⟨hw,he₂⟩ := mem_filter.mp hw
    exact cell_unique hy hw (he₁.symm.trans he₂)
  · rw [ite_eq_right he]
    have hn : (cell F q i x).filter (fun y => hi q i z = hi q i y) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy,hh⟩ := mem_filter.mp hy
      have hh' : part q i z = part q i y := congrArg (· % q) hh
      exact he (hh'.trans (lo_same (mem_filter.mp hy).2).2)
    rw [hn,card_empty,Nat.cast_zero]

lemma cell_cs (F : Finset ℕ) (q i x : ℕ) :
    occupancy F (lo q (i+1)) x ^ 2 ≤ occupancy F (part q i) x *
      ∑ y ∈ cell F q i x, 1 / occupancy F (hi q i) y := by
  let c := cell F q i x
  let w := occupancy F (hi q i)
  have he (y) (hy : y ∈ c) : 0 < w y := occupancy_pos _ (mem_filter.mp hy).1
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul c (r := fun _ => (1:ℝ))
    (f := w) (g := fun y => 1/w y)
    (fun y hy => (he _ hy).le) (fun y hy => (one_div_pos.mpr (he _ hy)).le)
    (fun y hy => by rw [one_pow,mul_one_div_cancel (he y hy).ne'])
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (cell_sum F q i x)
    (sum_nonneg fun y hy => (one_div_pos.mpr (he y hy)).le))

lemma cell_ratio {x : ℕ} (hx : x ∈ F) (q i : ℕ) :
    ∑ y ∈ cell F q i x, densityRatio F q i y ≤
    ∑ y ∈ cell F q i x, 1 / (occupancy F (hi q i) y * occupancy F (lo q i) y) := by
  let p := occupancy F (lo q i) x
  let m := occupancy F (part q i) x
  let n := occupancy F (lo q (i+1)) x
  have hp : 0 < p := occupancy_pos _ hx
  have hm : 0 < m := occupancy_pos _ hx
  calc
    _ = ∑ _y ∈ cell F q i x, n / (p*m) := by
      refine sum_congr rfl fun y hy => ?_
      have he := (mem_filter.mp hy).2
      have hh := lo_same he
      simp only [densityRatio,n,p,m,occupancy,he,hh.1,hh.2]
    _ ≤ (∑ y ∈ cell F q i x, 1/occupancy F (hi q i) y) / p := by
      rw [sum_const,nsmul_eq_mul]
      change n*(n/(p*m)) ≤ _/p
      field_simp
      linarith only [show n^2 ≤ m * ∑ y ∈ cell F q i x, 1/occupancy F (hi q i) y
        from cell_cs F q i x]
    _ = _ := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun y hy => ?_
      have he := lo_same (mem_filter.mp hy).2
      simp only [p,occupancy,he.1,mul_inv_rev,div_eq_mul_inv]
      ring

theorem conditional_bound (F : Finset ℕ) (q i : ℕ) :
    ∑ x ∈ F, densityRatio F q i x ≤ information F q i := by
  have he : ∀ x ∈ F, lo q (i+1) x ∈ F.image (lo q (i+1)) :=
    fun _ hx => mem_image_of_mem _ hx
  rw [information, ← sum_fiberwise_of_maps_to he, ← sum_fiberwise_of_maps_to he
    (fun x => 1 / (occupancy F (hi q i) x * occupancy F (lo q i) x))]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact cell_ratio hx q i

end Erdos749.Width.Blocks
