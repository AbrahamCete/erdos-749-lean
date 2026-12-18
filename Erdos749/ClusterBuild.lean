import Erdos749.ClusterScale

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Packets.Clusters

variable {h K : ℕ}

open Lift

/-!
Arbitrary finite old sets may be extended. The high-digit sets selected
by interpolation can change prime between consecutive prescribed peaks.
-/

def Good (h K X Y : ℕ) (D : Finset ℕ) :=
  ∀ i < h, (K+6)*(holes D (X*Y^i)).card ≤ 372*(X*Y^i)

def Capped (h K : ℕ) (D : Finset ℕ) := ∀ n : ℕ, ways D D n ≤ ceiling h K

variable {X Y R : ℕ} {D E : Finset ℕ}

lemma Good.mono (hd : Good h K X Y D) (he : D ⊆ E) : Good h K X Y E :=
  fun i hi => (Nat.mul_le_mul_left _ (holes_mono he _)).trans (hd i hi)

lemma empty_capped (h K : ℕ) : Capped h K ∅ := by simp [Capped,ways,solutions]

theorem extend (hh : 0 < h) (hy : threshold h K < Y) (hr : 7 ≤ R)
    (hx : ready K Y R < X) (hD : D ⊆ range R) (hc : Capped h K D) :
    ∃ E : Finset ℕ, D ⊆ E ∧ (∀ a ∈ E, a < 2*R → a ∈ D) ∧
      Capped h K E ∧ Good h K X Y E := by
  obtain ⟨Z,hz,hs⟩ := geometric_indices hh hy
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := fit_outer (ratio_pos hy) (by omega) hx
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨L⟩ := slopes_exist (by omega : 7 < p)
  let P := inflate L Z.D
  have ht (a : ℕ) (ha : a ∈ P) : 2*R ≤ a := by
    have hu := hz _ (mem_inflate.mp ha).2
    have hv := (Nat.le_div_iff_mul_le mod_pos).mp hu
    have hw := le_mod (p := p)
    omega
  have hb : Good h K X Y P := fun i hi => lift_error L (ratio_pos hy) h₂ h₃ (hs i hi)
  refine ⟨D ∪ P,subset_union_left,?_,?_,hb.mono subset_union_right⟩
  · intro a ha hl
    exact (mem_union.mp ha).resolve_right (fun h => hl.not_ge (ht _ h))
  · have hm := mixed_bound (Subset.trans hD (range_mono (by omega : R ≤ 2*p))) L Z.D
    exact ways_separated (by unfold ceiling; omega) hD ht hc (inflate_bound L Z.bound) hm

lemma trim_holes (D : Finset ℕ) (M : ℕ) :
    holes (D ∩ range M) M = holes D M := by
  ext s
  simp only [holes,Finset.mem_sdiff]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨ha,fun h => hb ?_⟩
    obtain ⟨u,hu,v,hv,he⟩ := mem_support.mp h
    have := mem_range.mp ha
    exact mem_support.mpr ⟨u,mem_inter.mpr ⟨hu,mem_range.mpr (by omega)⟩,v,
      mem_inter.mpr ⟨hv,mem_range.mpr (by omega)⟩,he⟩
  · exact fun h => ⟨h.1,fun hs => h.2 (support_mono inter_subset_left hs)⟩

/-- Finite version at the exact scales X, XY, ..., XY^(h-1).
One cap works for all ordered pairs of scales, including self sums.
The dependence on h is linear rather than exponential. -/
theorem finite_geometric (hh : 0 < h) (hy : threshold h K < Y) (hx : ready K Y 7 < X) :
    ∃ P : ℕ → Finset ℕ, Monotone P ∧
      (∀ i, P i ⊆ range (X*Y^i)) ∧
      (∀ i < h, (K+6)*(holes (P i) (X*Y^i)).card ≤ 372*(X*Y^i)) ∧
      (∀ i j n, ways (P i) (P j) n ≤ 144*(64*K+20)*(2*h+4) + 48) := by
  obtain ⟨E,_,_,he,hg⟩ := extend hh hy le_rfl hx (empty_subset _) (empty_capped _ _)
  let P (i : ℕ) := E ∩ range (X*Y^i)
  refine ⟨P,?_,fun _ => inter_subset_right,?_,?_⟩
  · intro i j hij
    exact inter_subset_inter Subset.rfl (range_mono (Nat.mul_le_mul_left X
      (Nat.pow_le_pow_right (ratio_pos hy) hij)))
  · intro i hi
    unfold P
    rw [trim_holes]
    exact hg i hi
  · intro i j n
    rw [← ceiling_eq]
    exact (ways_mono inter_subset_left inter_subset_left n).trans (he n)

end Erdos749.Packets.Clusters
