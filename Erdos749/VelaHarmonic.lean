import Erdos749.VelaDraw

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
  {w : Draw}

structure Trace where
  z : ℝ
  p : ℕ → ℝ
  q : ℕ → ℕ → ℝ
  sym : ∀ i j, q i j = q j i

namespace Trace

def mean (w : Draw) (A : Trace) := w.avg A.p
def duo (w : Draw) (A : Trace) := w.avg (w.row A.q)/2
def rise (w : Draw) (A : Trace) (i) := A.p i - w.avg A.p
def fall (w : Draw) (A : Trace) (i) := w.row A.q i - w.avg (w.row A.q)

def blend (t : ℕ → ℝ) (w : Draw) (A B : Trace) :=
  cube (t 0) (t 1) (t 2) (t 1+t 2) (2*t 2+t 3) (2*t 2+4*t 3+t 4)
      A.z (A.mean w) (A.duo w) B.z (B.mean w) (B.duo w) +
    w.avg (fun i => quad (t 1) (t 2) (t 2+t 3) (A.rise w i) (A.fall w i)
        (B.rise w i) (B.fall w i)) +
    t 2/2*w.avg (fun i => w.avg (fun j => w.center A.q i j * w.center B.q i j))

lemma Band_psd (h : Band μ β) (C : Finset V) (w : Draw) (D : V → Trace) :
    PSD C (fun X Y => blend (seq μ β) w (D X) (D Y)) := by
  have ht := h.pos
  have hm := h.low
  unfold blend
  apply PSD.add
  · apply PSD.add
    · intro b
      rw [top_check C _ (fun X => (D X).z) (fun X => (D X).mean w) (fun X => (D X).duo w)]
      exact cube_nn (by simp [seq,factor];linarith) h.pivot h.third _ _ _
    apply Draw.psd
    intro i b
    rw [mid_check C _ (fun X => (D X).rise w i) (fun X => (D X).fall w i)]
    apply quad_nn _ h.second
    have hu : 0 < μ := by linarith
    simp [seq,factor]; positivity
  apply PSD.scale
  · apply Draw.psd
    intro i
    apply Draw.psd
    intro j
    exact PSD.rank C (fun X => w.center (D X).q i j)
  have hu : 0 < μ := by linarith
  simp [seq,factor];positivity

def freq (A : Trace) (w : Draw) (i : ℕ) := w.row A.q i

def lead (t : ℕ → ℝ) (w : Draw) (A B : Trace) :=
  cube (t 0) (t 1) (t 2) (t 2) (t 3) (t 4) A.z (A.mean w) (A.duo w)
    B.z (B.mean w) (B.duo w)

def echo (t : ℕ → ℝ) (w : Draw) (A B : Trace) :=
  w.avg (fun i => quad (t 1) (t 2) (t 3) (A.p i) (A.freq w i) (B.p i) (B.freq w i))

def last (t : ℕ → ℝ) (w : Draw) (A B : Trace) :=
  t 2/2*w.avg (fun i => w.avg (fun j => A.q i j * B.q i j))

lemma blend_eq (t : ℕ → ℝ) (w : Draw) (A B : Trace) :
    blend t w A B = lead t w A B + echo t w A B + last t w A B := by
  unfold blend lead echo last
  rw [w.residual A.sym B.sym]
  have hl (u : ℝ) (f g : ℕ → ℝ) :
      w.avg (fun i => f i * (u * g i)) = u * w.avg (fun i => f i * g i) := by
    rw [← Draw.left]; congr; funext; ring
  simp only [mean,duo,rise,fall,freq,cube,quad,mul_add,mul_sub,sub_mul,Draw.add,Draw.sub,
    hl,Draw.left,Draw.right,Draw.const]
  ring

end Trace

end Erdos749.Moment.Vela
