import Erdos749.VelaCone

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

variable {d' J₀ : ℕ} {η : ℝ}

/-- At fixed s,d, one slack vector satisfies every provable predicate
on every horizon, including the whole tail of prefix tests. -/
theorem simultaneous (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d : ℕ,
      ∃ h : ℕ → ℝ, (∀ n, 0 ≤ h n ∧ h n ≤ 1) ∧
        (∀ J : ℕ, C*B^s*(d+17*s+41:ℝ)^2 ≤ J → ∑ n ∈ range J, h n < η*J) ∧
        ∀ L goal, Proof s d L goal → goal h := by
  obtain ⟨C,hC,B,hB,h⟩ := growing hη
  refine ⟨C,hC,B,hB,fun s d => ?_⟩
  obtain ⟨g,_,_,hp,hq⟩ := h s d
  exact ⟨g,(hp 0).slack,hq,fun L _ hl => hl.dual (hp L)⟩

/-- A proof that some prefix after a specified start must be bad. -/
def Tail (s d J₀ L : ℕ) (η : ℝ) := Proof s d L fun h =>
  ∃ J : ℕ, J₀ ≤ J ∧ J ≤ L ∧ η*J ≤ ∑ n ∈ range J, h n

theorem Tail.sound (hp : Tail s d' J₀ L η) (hF : F ⊆ range L)
    (hc : ∀ n, sumRep (↑F : Set ℕ) n ≤ 8) :
    ∃ J : ℕ, J₀ ≤ J ∧ J ≤ L ∧
      η*J ≤ ((range J).filter (fun n => sumRep (↑F : Set ℕ) n = 0)).card := by
  obtain ⟨J,hJ,hL,he⟩ := Proof.sound hp hF hc
  refine ⟨J,hJ,hL,?_⟩
  simpa only [Exposure.miss,sum_boole] using he

theorem growing_no_tail (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d J₀ L : ℕ,
      C*B^s*(d+17*s+41:ℝ)^2 ≤ J₀ → ¬ Tail s d J₀ L η := by
  obtain ⟨C,hC,B,hB,h⟩ := simultaneous hη
  refine ⟨C,hC,B,hB,fun s d J₀ L hJ₀ ht => ?_⟩
  obtain ⟨_,_,hq,hp⟩ := h s d
  obtain ⟨J,hJ,_,he⟩ := hp L _ ht
  exact (hq J (hJ₀.trans (Nat.cast_le.mpr hJ))).not_ge he

theorem no_tail (s d : ℕ) (hη : 0 < η) :
    ∀ᶠ J₀ in atTop, ∀ L, ¬ Tail s d J₀ L η := by
  obtain ⟨_,_,_,_,h⟩ := growing_no_tail hη
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)).mono
    fun J₀ hh L => h s d J₀ L hh

theorem growing_no_gap (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d J L : ℕ,
      C*B^s*(d+17*s+41:ℝ)^2 ≤ J → ∀ z, Proof s d L (fun h => z ≤ ∑ n ∈ range J, h n) →
        z < η*J := by
  obtain ⟨C,hC,B,hB,h⟩ := simultaneous hη
  refine ⟨C,hC,B,hB,fun s d J L hJ z hz => ?_⟩
  obtain ⟨_,_,hq,hp⟩ := h s d
  exact lt_of_le_of_lt (hp L _ hz) (hq J hJ)

end Erdos749.Moment.Vela
