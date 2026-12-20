import Erdos749.VelaSquare

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Vela

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

  {μ β : ℝ}

structure Draw where
  S : V
  p : ℕ → ℝ
  nn : ∀ i, 0 ≤ p i
  unit : ∑ i ∈ S, p i = 1

namespace Draw
variable (w : Draw)

def avg (f : ℕ → ℝ) := ∑ i ∈ w.S, w.p i * f i

lemma add (f g : ℕ → ℝ) : w.avg (fun i => f i + g i) = w.avg f + w.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

lemma sub (f g : ℕ → ℝ) : w.avg (fun i => f i - g i) = w.avg f - w.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma left (u : ℝ) (f : ℕ → ℝ) : w.avg (fun i => u * f i) = u * w.avg f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma right (u : ℝ) (f : ℕ → ℝ) : w.avg (fun i => f i * u) = w.avg f * u := by
  rw [avg,avg,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma const (u : ℝ) : w.avg (fun _ => u) = u := by rw [avg,← sum_mul,w.unit,one_mul]

lemma before (i : ℕ) (hi : i ∈ w.S) (c : ℝ) :
    w.avg (fun j => if i = j then c else 0) = w.p i * c := by
  simp only [avg,mul_ite,mul_zero]
  simp [hi]

lemma both (f g : ℕ → ℝ) :
    w.avg (fun i => (f i - w.avg f) * (g i - w.avg g)) =
      w.avg (fun i => f i * g i) - w.avg f * w.avg g := by
  simp only [sub_mul,mul_sub,sub,left,right,const]
  ring

lemma psd {H : ℕ → Matrix} (h : ∀ i, PSD C (H i)) :
    PSD C (fun X Y => w.avg (fun i => H i X Y)) := by
  intro b
  have hh := sum_nonneg (s:=w.S) (f:=fun i => w.p i * check C b (H i))
    (fun i _ => mul_nonneg (w.nn i) (h i b))
  apply hh.trans_eq
  simp only [check,avg,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {f g : ℕ → ℕ → ℝ}

def row (f : ℕ → ℕ → ℝ) (i : ℕ) := w.avg (f i)
def center (f : ℕ → ℕ → ℝ) (i j : ℕ) :=
  f i j - w.row f i - w.row f j + w.avg (w.row f)

lemma column (hf : ∀ i j, f i j = f j i) (i : ℕ) :
    w.avg (fun j => f j i) = w.row f i := by
  unfold row; congr; funext; exact hf _ _

lemma cross (hf : ∀ i j, f i j = f j i) (g : ℕ → ℝ) :
    w.avg (fun i => w.avg (fun j => f i j * g j)) =
      w.avg (fun i => w.row f i * g i) := by
  simp only [avg,row,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hf j i]; ring


lemma axis (f : ℕ → ℕ → ℝ) (i) :
    w.row (w.center f) i = 0 := by
  change w.avg (fun j => f i j - w.row f i - w.row f j + w.avg (w.row f)) = 0
  rw [add,sub,sub,const,const]
  change w.row f i - w.row f i - w.avg (w.row f) + w.avg (w.row f) = 0
  ring

lemma symmetry (hf : ∀ i j, f i j = f j i) (i j) : w.center f i j = w.center f j i := by
  unfold center;rw [hf i j];ring

lemma subtract (hf : ∀ i j, f i j = f j i) (g : ℕ → ℕ → ℝ) :
    w.avg (fun i => w.avg (fun j => f i j * w.center g i j)) =
      w.avg (fun i => w.avg (fun j => f i j * g i j)) -
      2 * w.avg (fun i => w.row f i * w.row g i) + w.avg (w.row f)*w.avg (w.row g) := by
  simp only [center,mul_add,mul_sub,add,sub,right]
  rw [w.cross hf]
  unfold row
  ring

lemma residual (hf : ∀ i j, f i j = f j i) (hg : ∀ i j, g i j = g j i) :
    w.avg (fun i => w.avg (fun j => w.center f i j * w.center g i j)) =
      w.avg (fun i => w.avg (fun j => f i j * g i j)) -
      2 * w.avg (fun i => w.row f i * w.row g i) + w.avg (w.row f)*w.avg (w.row g) := by
  simp_rw [mul_comm (w.center f _ _) (w.center g _ _)]
  rw [w.subtract (w.symmetry hg)]
  rw [show w.row (w.center g) = fun _ => 0 from funext (w.axis g)]
  simp only [zero_mul,const,mul_zero,sub_zero,add_zero]
  simp_rw [mul_comm (w.center g _ _) (f _ _)]
  exact w.subtract hf _

end Draw

end Erdos749.Moment.Vela
