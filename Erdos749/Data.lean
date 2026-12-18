import Erdos749.Weights

open Finset MeasureTheory Real
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
A certificate has two sets of crossed rows, optional product squares,
diagonal penalties, and affine squares for the moving averages. The
integer scales a and b represent amplitude and tangent abscissa b/a.
-/

structure Data where
  high : List Row
  low : List Row
  product : List P
  diag : List Row
  affine : List (P × ℤ)
  a : ℤ
  b : ℤ
  scale : ℤ

namespace Data

def kernel (d : Data) :=
  plusG (sumG d.high rowGrid) (sumG d.product fun p => tensor p p)

def floorKernel (d : Data) :=
  plusG (sumG d.low rowGrid)
    (plusG [[d.a*d.a]] (sumG d.affine fun p => tensor p.1 p.1))

def cost (d : Data) := d.b*d.b + (d.affine.map fun p => p.2*p.2).sum

def weight (d : Data) := (d.diag.map fun w => rowMean w * rowMean w).sum

def credit (d : Data) :=
  plus (sumP d.high rowDiag) (plus (times (-1) (sumP d.diag rowDiag))
    (plus [d.weight + 2*d.a*d.b] (sumP d.affine fun p => times (2*p.2) p.1)))

def gainP (d : Data) (g : ℕ) :=
  plus d.credit (plus [-2*(g:ℤ)*d.scale] (times (-2) (along d.kernel)))

def slackGrid (d : Data) (g : ℕ) :=
  plusG (timesG (4 * ((g:ℤ)-1)) (plusG [[d.scale]] (timesG (-1) d.kernel)))
    (plusG (tensor (d.gainP g) [1]) (tensor [1] (d.gainP g)))

def residual (d : Data) :=
  plusG d.kernel (plusG (timesG (-1) d.floorKernel) [[-1]])

structure Valid (d : Data) (g : ℕ) : Prop where
  gt : 1 < g
  ap : 0 < d.a
  bp : 0 < d.b
  sp : 0 < d.scale
  price : d.weight ≤ d.a*d.b
  gain : ∀ x ∈ Set.Ico (0:ℝ) 1, 0 ≤ val (d.gainP g) x
  slack : ∀ x ∈ Set.Ico (0:ℝ) 1, ∀ y ∈ Set.Ico (0:ℝ) 1, 0 ≤ onGrid (d.slackGrid g) x y
  strict : ∀ x ∈ Set.Ico (0:ℝ) 1, ∀ y ∈ Set.Ico (0:ℝ) 1, 0 ≤ onGrid d.residual x y

theorem verify (d : Data) (g m : ℕ) (hg : 1 < g)
    (ha : 0 < d.a) (hb : 0 < d.b) (hc : 0 < d.scale) (hp : d.weight ≤ d.a*d.b)
    (h₁ : okP m (d.gainP g) = true) (h₂ : okG m (d.slackGrid g) = true)
    (h₃ : okG m d.residual = true) : d.Valid g :=
  ⟨hg,ha,hb,hc,hp,fun _ hx => okP_sound h₁ hx, fun _ hx _ hy => okG_sound h₂ hx hy,
    fun _ hx _ hy => okG_sound h₃ hx hy⟩

structure Limited (d : Data) (g M : ℕ) : Prop where
  valid : d.Valid g
  pos : 0 < M
  small : ∀ x ∈ Set.Ico (0:ℝ) 1, (M:ℝ) * val (d.gainP g) x ≤ d.scale

theorem limit (d : Data) (g M m : ℕ) (h : d.Valid g) (hp : 0 < M)
    (ht : okP m (plus [d.scale] (times (-(M:ℤ)) (d.gainP g))) = true) :
    d.Limited g M := by
  refine ⟨h,hp,?_⟩
  intro x hx
  have he := okP_sound ht hx
  simp [val] at he
  linarith

end Data

theorem sumG_cons {α : Type} (x : α) (l : List α) (f : α → Grid) :
    sumG (x::l) f = plusG (f x) (sumG l f) := rfl
theorem sumG_nil {α : Type} (f : α → Grid) : sumG [] f = [] := rfl
theorem sumP_cons {α : Type} (x : α) (l : List α) (f : α → P) :
    sumP (x::l) f = plus (f x) (sumP l f) := rfl
theorem sumP_nil {α : Type} (f : α → P) : sumP [] f = [] := rfl

end Erdos749.Angular
