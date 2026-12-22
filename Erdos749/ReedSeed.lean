import Erdos749.ReedPlace

/-! A low, settled integer panel as the input to a reset. All subsequent
places can be reserved while specifying this panel. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

variable {B : Bed} {f : Word} {n j : ℕ} {A : Finset ℕ} {δ : ℝ}
  {R : Type*} [CommRing R] [Fintype R] {E : Word →+* R}

def tolerance (j : ℕ) (δ : ℝ) := 2 * Scale.error j + 4 * δ

def Bright (B : Bed) (j : ℕ) (f : Word) (δ : ℝ) (E : Word →+* R)
    (a : Fin (width j) → R) :=
  (#(dark (stock E (barn B j (f.natDegree/2))) a) : ℝ) ≤
    #(invertible R) * tolerance j δ

structure Seed (B : Bed) (j : ℕ) (f : Word) (n : ℕ) (A : Finset ℕ) (δ : ℝ) : Prop where
  start : 2048 ≤ j
  model : ∃ (R : Type) (_ : CommRing R) (_ : Fintype R) (E : Word →+* R) (c : Dial R n)
      (a : Fin (width j) → R), Station E f ∧ Safe E B ∧ deficit R ≤ δ ∧
        Bright B j f δ E a ∧ A = c.atoms (listing E (barn B j (f.natDegree/2)) a)

theorem Seed.panel (W : Seed B j f n A δ) : Panel n A (tolerance j δ) (peak j) := by
  obtain ⟨R,_,_,E,c,a,D,_,_,ha,rfl⟩ := W.model
  exact c.panel (fun z _ => (listing_cap D (by omega) (barn_packet ..) a z).trans
    (listed (le_trans (by decide) W.start)))
    ((Nat.cast_le.mpr (card_le_card (listing_missing a))).trans ha)

theorem initiate (D : Station E f) (hB : Clean B) (hE : Safe E B) (hj : 2048 ≤ j)
    (hu : 2^(1002*j) ≤ f.natDegree) (hv : f.natDegree ≤ 2^(1002*(j+1)))
    (hδ : deficit R ≤ δ) : ∃ a : Fin (width j) → R, Bright B j f δ E a := by
  have hh := trials_full D hB hE hj hu hv
  obtain ⟨a,ha⟩ := bright (show stock E (barn B j (f.natDegree/2)) ⊆ invertible R from
    stock_unit) ((by positivity : (0:ℝ) < 2^j).trans_le hh)
  refine ⟨a,ha.trans (mul_le_mul_of_nonneg_left ((miss hh).trans ?_) (unit_pop _).le)⟩
  unfold tolerance
  linarith [Scale.error_pos j,deficit_pos R]

theorem sow_seed (hf : Irreducible f) (hb : f ∈ B) (hB : Clean B) (hj : 2048 ≤ j)
    (hu : 2^(1002*j) ≤ f.natDegree) (hv : f.natDegree ≤ 2^(1002*(j+1))) :
    ∃ A, Seed B j f (period f.natDegree) A (Scale.error f.natDegree) := by
  obtain ⟨R,_,_,H,D,⟨c⟩⟩ := field_chart hf
  have he := field_safe D hf hb
  have hd := (field_deficit D.volume).le
  obtain ⟨a,ha⟩ := initiate D hB he hj hu hv hd
  exact ⟨_,hj,R,inferInstance,inferInstance,H.read,c,a,D,he,hd,ha,rfl⟩

end Power

end Erdos749.Reed
