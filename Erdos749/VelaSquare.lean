import Erdos749.VelaMinor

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

abbrev Matrix := V → V → ℝ

def check (C : Finset V) (b : M) (H : Matrix) :=
  ∑ X ∈ C, ∑ Y ∈ C, b X * b Y * H X Y

def PSD (C : Finset V) (H : Matrix) := ∀ b : M, 0 ≤ check C b H

lemma PSD.add {H J : Matrix} (h : PSD C H) (g : PSD C J) :
    PSD C (fun X Y => H X Y + J X Y) := by
  intro b
  simp only [check,mul_add,sum_add_distrib]
  exact add_nonneg (h b) (g b)

lemma PSD.scale {H : Matrix} {u : ℝ} (h : PSD C H) (hu : 0 ≤ u) :
    PSD C (fun X Y => u * H X Y) := by
  intro b
  have hh := mul_nonneg hu (h b)
  simp only [check,mul_sum] at hh ⊢
  exact hh.trans_eq (sum_congr rfl fun X _ => sum_congr rfl fun Y _ => by ring)

lemma PSD.rank (C : Finset V) (v : M) : PSD C (fun X Y => v X * v Y) := by
  intro b
  apply (sq_nonneg (∑ X ∈ C, b X * v X)).trans_eq
  rw [sq,sum_mul,check]
  refine sum_congr rfl fun X _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def quad (a b c x y u v : ℝ) :=
  x*(a*u+b*v) + y*(b*u+c*v)

def cube (a b c d e f x y z u v w : ℝ) :=
  x*(a*u+b*v+c*w) + y*(b*u+d*v+e*w) + z*(c*u+e*v+f*w)

lemma quad_nn {a b c : ℝ} (h0 : 0 < a) (h1 : 0 ≤ minor a b c) (x y : ℝ) :
    0 ≤ quad a b c x y x y := by
  apply nonneg_of_mul_nonneg_right _ h0
  unfold quad
  have hh := mul_nonneg h1 (sq_nonneg y)
  unfold minor at hh
  linarith only [sq_nonneg (a*x+b*y),hh]

lemma cube_nn {a b c d e f : ℝ} (h0 : 0 < a) (h1 : 0 < minor a b d)
    (h2 : 0 ≤ det a b c d e f) (x y z : ℝ) :
    0 ≤ cube a b c d e f x y z x y z := by
  have hh := quad_nn h1 (b:=a*e-b*c) (c:=a*f-c^2) (by
    have hg := mul_nonneg h0.le h2
    unfold det minor at *
    linarith only [hg]) y z
  apply nonneg_of_mul_nonneg_right _ h0
  unfold cube
  unfold quad minor at hh
  linarith only [sq_nonneg (a*x+b*y+c*z),hh]

def dot (C : Finset V) (b u : M) := ∑ X ∈ C, b X * u X

lemma top_check (C : Finset V) (t : ℕ → ℝ) (x y z : M) (b : M) :
    check C b (fun X Y =>
      cube (t 0) (t 1) (t 2) (t 1+t 2) (2*t 2+t 3) (2*t 2+4*t 3+t 4)
        (x X) (y X) (z X) (x Y) (y Y) (z Y)) =
      cube (t 0) (t 1) (t 2) (t 1+t 2) (2*t 2+t 3) (2*t 2+4*t 3+t 4)
        (dot C b x) (dot C b y) (dot C b z) (dot C b x) (dot C b y) (dot C b z) := by
  simp only [cube,dot,check,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  ring

lemma mid_check (C : Finset V) (t : ℕ → ℝ) (x y : M) (b : M) :
    check C b (fun X Y => quad (t 1) (t 2) (t 2+t 3) (x X) (y X) (x Y) (y Y)) =
      quad (t 1) (t 2) (t 2+t 3) (dot C b x) (dot C b y) (dot C b x) (dot C b y) := by
  simp only [quad,dot,check,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  ring

end Erdos749.Moment.Vela
