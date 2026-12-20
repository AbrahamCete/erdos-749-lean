import Erdos749.HorizonResidue

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Horizon

open Mosaic Quint Localize Sextet
variable {X Y S T D P Q I U Z : V} {i j q m n k N R H L s t a₁ a₂ a₃ : ℕ}
  {a : Coin} {K δ σ c b : ℝ} {C G : Finset V}

def family (i q m : ℕ) :=
  (range (41*(q*m))).powerset.filter (Arc i q (q*m))

lemma induced (_hi : i < q) (hy : Y ∈ family i q m) : Arc i q (q*m) Y :=
  (mem_filter.mp hy).2

lemma at_scale (hi : i < q) (hn : 41*(q*m) ≤ N) (hy : Y ∈ family i q m) :
    Y ∈ six N := by
  have h := induced hi hy
  exact small_iff.mpr ⟨fun _ hj => mem_range.mpr ((h.zone hj).2.trans_le hn),h.size.le⟩

end Erdos749.Moment.Horizon
