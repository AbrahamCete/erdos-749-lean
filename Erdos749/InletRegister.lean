import Erdos749.InletTonnage
import Erdos749.BeaconSupply
import Erdos749.BeaconOnline

/-! A chart of bins is sampled once, not once per old target. The
tilt is paid only for columns whose high coordinate is in range. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

variable {r s : ZMod P}

variable {F : ℕ → Finset (ZMod P)}
open Erdos749.Trellis
open Erdos749.Beacon Real
variable {b B : ℝ} {M : Finset (Finset (ZMod P))}

omit [NeZero K] in
lemma enroll {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → Finset (ZMod P)}
    (hm : Meter m f M b B) (hb : 0 < b) (w : ℕ) (X Y : Finset ℕ) (K : ℕ)
    (a : ZMod P × ZMod P) (hM : ∀ i : ZMod K, trayLow Y a i ∈ M)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ η : ℕ → Ω, ∀ t < w, ∀ i < 3,
      ∑ x ∈ board X P K t,
        debit m B (gathered Y K a t i x) (f (η x)) t θ ≤ b * log (↑(w*3 : ℕ)) := by
  let Q := Fin w × Fin 3
  let u (x : ℕ) (q : Q) := if x ∈ board X P K q.1 then θ else (0:ℝ)
  obtain ⟨η,hη⟩ := hm.sync hb
    (fun x (q : Q) => gathered Y K a q.1 q.2 x)
    (fun _ q => (q.1.val:ZMod P)) u
    (fun _ _ => by unfold u; split <;> first | exact hθ | exact le_rfl) (fun _ _ _ => hM _)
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

lemma meter_log (hw : 0 < w) (hl : w ≤ 2^(3*m)) (hm : 2 ≤ m) :
    log (↑(w*3 : ℕ)) ≤ 4*m := by
  have hh : w*3 ≤ 2^(4*m) := Reed.Power.mul hl (show 3 ≤ 2^2 by decide) (by omega)
  calc
    _ ≤ log ((2:ℝ)^(4*m)) := log_le_log (by positivity) (by exact_mod_cast hh)
    _ = ↑(4*m : ℕ)*log 2 := log_pow ..
    _ ≤ _ := by
      push_cast
      exact mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])

end Erdos749.Inlet
