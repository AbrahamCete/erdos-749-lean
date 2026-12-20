import Erdos749.MosaicWeight

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! A single inclusion kernel at all horizons. Its Boolean Möbius
inverse is signed, but exactly supported on globally capped inputs. -/

variable {X Y S T : V} {n i j R : ℕ} (a : Coin)

def kernel (a : Coin) (R : ℕ) (X : V) :=
  if X.card ≤ R then wt a X * mass X else 0

def E (a : Coin) (R : ℕ) (S : V) : M →ₗ[ℝ] ℝ where
  toFun f := ∑ F ∈ S.powerset, Marked.invert S (kernel a R) F * f F
  map_add' := by intros; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma supported (h : Marked.invert S (kernel a R) X ≠ 0) : X.card ≤ R ∧ Safe X := by
  obtain ⟨T,ht,hg⟩ := exists_ne_zero_of_sum_ne_zero h
  have he := right_ne_zero_of_mul hg
  have hs : X ⊆ T := (mem_filter.mp ht).2
  rw [kernel] at he
  split_ifs at he with hh
  · refine ⟨(card_le_card hs).trans hh,fun n => (rmono hs n).trans ?_⟩
    by_contra hn
    exact he (by rw [mass_zero (show ¬ Safe T from fun g => hn (g n)),mul_zero])
  · contradiction

lemma restrict {f g : M} (h : ∀ F ⊆ S, Safe F → f F = g F) :
    E a R S f = E a R S g := by
  refine sum_congr rfl fun F hF => ?_
  by_cases hg : Marked.invert S (kernel a R) F = 0
  · rw [hg,zero_mul,zero_mul]
  rw [h _ (mem_powerset.mp hF) (supported a hg).2]

lemma cong {f g : M} (h : ∀ F ⊆ S, f F = g F) : E a R S f = E a R S g :=
  restrict a fun F hF _ => h F hF

lemma read (h : X ⊆ S) : E a R S (Marked.test X) = kernel a R X := Marked.marginal h _

lemma expand_ind (S X : V) :
    (fun F => if X = S ∩ F then (1:ℝ) else 0) =
      ∑ T ∈ S.powerset with X ⊆ T, ((-1:ℝ)^(T.card+X.card)) • Marked.test T := by
  ext F
  have hh : (if X = S ∩ F then (1:ℝ) else 0) =
      (-1:ℝ)^((S ∩ F).card+X.card) * (if X = S ∩ F then (1:ℝ) else 0) := by
    split
    next h => rw [h,← two_mul,pow_mul];norm_num
    · ring
  rw [hh,← Marked.cancel X (show S ∩ F ⊆ S from inter_subset_left),Finset.sum_apply,Finset.mul_sum]
  simp only [sum_filter,Pi.smul_apply,smul_eq_mul,Marked.test]
  refine sum_congr rfl fun T ht => ?_
  have he : T ⊆ S ∩ F ↔ T ⊆ F :=
    ⟨fun g => g.trans inter_subset_right,fun g => subset_inter (mem_powerset.mp ht) g⟩
  simp only [he]
  split_ifs <;> first | ring1 | tauto | skip
  rw [← pow_add,mul_one,show (S ∩ F).card + X.card + ((S ∩ F).card + T.card) =
    2*(S ∩ F).card + (T.card + X.card) by omega,pow_add,pow_mul]
  norm_num

lemma project_atom (h : S ⊆ T) (X) :
    E a R T (fun F => if X = S ∩ F then 1 else 0) = Marked.invert S (kernel a R) X := by
  rw [expand_ind,map_sum]
  refine sum_congr rfl fun W hw => ?_
  rw [map_smul,smul_eq_mul,read a ((mem_powerset.mp (mem_filter.mp hw).1).trans h)]

theorem projective (h : S ⊆ T) (f : M) :
    E a R T (fun F => f (S ∩ F)) = E a R S f := by
  have he : (fun F => f (S ∩ F)) =
      ∑ X ∈ S.powerset, f X • (fun F => if X = S ∩ F then (1:ℝ) else 0) := by
    ext F
    simp [Finset.sum_apply,mul_ite,inter_subset_left]
  rw [he,map_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [map_smul,smul_eq_mul,project_atom a h,mul_comm]

lemma unit (R S) (x : ℝ) : E a R S (fun _ => x) = x := by
  have he : (fun _ : V => x) = x • Marked.test ∅ := by ext; simp [Marked.test]
  rw [he,map_smul,read a (empty_subset _)]
  simp [kernel,wt,mass,values]

end Erdos749.Moment.Mosaic
