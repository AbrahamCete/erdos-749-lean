import Erdos749.HorizonPoints

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Horizon

open Mosaic Quint Localize Sextet
variable {X Y S T D P Q I U Z : V} {i j q m n k N R H L s t a₁ a₂ a₃ : ℕ}
  {a : Coin} {K δ σ c b : ℝ} {C G : Finset V}
  {B u r ε : ℝ}

def Upper (a : Coin) (B : ℝ) := ∀ j : ℕ, (j+1:ℝ) * a.p j ^ 2 ≤ B

lemma product_floor (a : Coin) (hb : 0 ≤ b) (hh : ∀ j ∈ Y, b ≤ a.p j ^ 2) :
    b^Y.card ≤ wt a Y ^ 2 := by
  induction Y using Finset.induction_on with
  | empty => simp [wt]
  | @insert j Y hj ih =>
    rw [card_insert_of_notMem hj,pow_succ',wt,prod_insert hj,mul_pow]
    exact mul_le_mul (hh j (mem_insert_self _ _))
      (ih fun k hk => hh k (mem_insert_of_mem hk)) (by positivity) (sq_nonneg _)

lemma central_floor (t : ℕ) : 1 ≤ (4*t+1:ℝ)*central t^2 := by
  induction t with
  | zero => norm_num [central]
  | succ t ih =>
    rw [central]
    push_cast
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ih (sq_nonneg ((t:ℝ)+1)),
      sq_nonneg (central t)]

variable {z : Prism.Tile δ ε}

lemma pattern (h : Prism.Pattern u r z a) : Upper a (r^2*z.L) := by
  intro j
  have hr := sq_nonneg r
  have hh : (j:ℝ)+1 ≤ z.L*((j/z.L:ℕ)+1:ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ j z.Lpos
  have he := Prism.pulse_size z.L j z.S
  rw [h.price,mul_pow]
  apply (mul_le_mul hh (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.1 he.2 2) hr)
    (by positivity) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left (central_sq (j/z.L))
    (show 0 ≤ r^2*z.L by positivity)]

lemma lane (h : Prism.Pattern u r z a) (hj : j%z.L ∈ z.S) :
    r^2/4 ≤ ((j/z.L:ℕ)+1:ℝ) * a.p j ^ 2 := by
  rw [h.price,Prism.pulse_eq,ite_eq_left hj,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (central_floor (j/z.L)) (sq_nonneg r),
    mul_nonneg (sq_nonneg r) (sq_nonneg (central (j/z.L)))]

lemma first (h : Prism.Pattern u r z a) (hi : i ∈ z.S) :
    wt a (anchor i z.L) = u/z.U := by
  have hh := mem_range.mp (z.size hi)
  have he : i ∉ ({i+z.L}:V) := by simp; omega
  rw [anchor,wt,prod_insert he,prod_singleton,h.price,h.price,
    Prism.pulse_eq,Prism.pulse_eq,Nat.add_mod_right,Nat.mod_eq_of_lt hh,ite_eq_left hi,
    ite_eq_left hi,Nat.add_div_right _ z.Lpos,Nat.div_eq_of_lt hh]
  norm_num [central]
  rw [← mul_assoc,← sq,h.scale]
  ring

lemma single (h : Prism.Pattern u r z a) (hi : i ∈ z.S) (hm : 0 < m)
    {d : Draw} (hd : d ∈ draws i z.L m z.S) :
    (r^2/(164*m))^3 ≤ wt a (column i z.L m d) := by
  have hi' := mem_range.mp (z.size hi)
  have hs := shape z.size hi' hd
  have hh (j) (hj : j ∈ column i z.L m d) : r^2/(164*m) ≤ a.p j ^ 2 := by
    have hk : j/z.L < 41*m :=
      (Nat.div_lt_iff_lt_mul z.Lpos).mpr (by rw [mul_right_comm, mul_assoc];exact (hs.zone hj).2)
    have he : ((j/z.L:ℕ):ℝ)+1 ≤ 41*m := by exact_mod_cast hk
    rw [div_le_iff₀ (by positivity)]
    linarith only [lane h (residues z.size hi' hd hj),
      mul_le_mul_of_nonneg_right he (sq_nonneg (a.p j))]
  have he := product_floor a (by positivity) hh
  rw [hs.count] at he
  exact le_of_sq_le_sq (by rwa [← pow_mul]) (wt_pos a _)

theorem many (h : Prism.Pattern u r z a) (hi : i ∈ z.S) (hm : 0 < m) :
    (tags i z.L z.S).card * (r^2/164)^3 ≤ weightSum a (family i z.L m) := by
  have hi' := mem_range.mp (z.size hi)
  have he : (draws i z.L m z.S).image (column i z.L m) ⊆ family i z.L m := by
    intro Y hy
    obtain ⟨_,hd,rfl⟩ := mem_image.mp hy
    exact used z.size hi' hd
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg he (fun X _ _ => wt_pos a X))
  rw [sum_image (distinct z.size hi' m)]
  apply le_trans _ (sum_le_sum (fun d hd => single h hi hm (d := d) hd))
  rw [sum_const,nsmul_eq_mul,draws,card_product,card_product,card_product,card_range]
  push_cast
  field_simp
  exact le_rfl

end Erdos749.Moment.Horizon
