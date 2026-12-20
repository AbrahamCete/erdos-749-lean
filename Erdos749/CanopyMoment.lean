import Erdos749.CanopyCandidates

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}
variable {U : Finset (Tape p)} {B : Finset (Address p)} {V : Finset (Table p)}
variable {r₀ : Pattern p}

lemma class_sum (h : Far T S s) (hc : Curve c.limit g) (hp : 2 < p)
    (hT : Loaded B T) (hS : Loaded B S) (hu : Input T S s U) (hy : Y ⊆ U)
    (hw : W ⊆ U \ Y) (he : ∀ x ∈ W, pattern T s Y x = r₀)
    (hz : ∀ x ∈ W, possible T S s g t z (stock B) Y x) :
    (∑ x ∈ W, (past (stock B) (Pass T S s g t z) (insert x Y)).card) * p^(s/2) ≤
      (past (stock B) (Pass T S s g t z) Y).card * 2^c.limit := by
  let k := (vacant T s r₀).card
  have hh := candidate h hc hp hu (hw.trans sdiff_subset) he hz
  have hu' := sum_le_card_nsmul W _ _ (fun x hx =>
    resample h hT hS hu hy (hw hx) (he x hx) g t z)
  rw [← Finset.sum_mul, smul_eq_mul] at hu'
  have he' : p^(s+k) = p^(s/2) * (p^(s-s/2) * p^k) := by
    rw [← pow_add, ← pow_add, show s/2 + (s-s/2 + k) = s+k by omega]
  rw [he'] at hu'
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p^(s-s/2) * p^k by positivity)
  rw [mul_assoc]
  apply hu'.trans
  apply (Nat.mul_le_mul_right _ hh).trans
  exact le_of_eq (by unfold k; ac_rfl)

def Config.tax (c : Config) (m : ℕ) := (m+1)^(c.D+3) * 2^c.limit

theorem one_more (h : Far T S s) (hc : Curve c.limit g) (hp : 2 < p)
    (hT : Loaded B T) (hS : Loaded B S) (hu : Input T S s U) (hy : Y ⊆ U)
    (hm : Y.card < m) (t z : Tape p) :
    (∑ x ∈ U \ Y, (past (stock B) (Pass T S s g t z) (insert x Y)).card) * p^(s/2) ≤
      (past (stock B) (Pass T S s g t z) Y).card * c.tax m := by
  let F (x : Tape p) := (past (stock B) (Pass T S s g t z) (insert x Y)).card
  let W := (U \ Y).filter (possible T S s g t z (stock B) Y)
  let A := (past (stock B) (Pass T S s g t z) Y).card
  let J := W.image (pattern T s Y)
  have he : ∑ x ∈ W, F x = ∑ x ∈ U \ Y, F x :=
    sum_filter_of_ne fun _ _ hh => card_pos.mp (Nat.pos_of_ne_zero hh)
  have hi : ∀ x ∈ W, pattern T s Y x ∈ J := fun _ hx => mem_image_of_mem _ hx
  have hh (r₀ : Pattern p) (_ : r₀ ∈ J) :
      (∑ x ∈ W with pattern T s Y x = r₀, F x) * p^(s/2) ≤ A * 2^c.limit :=
    class_sum h hc hp hT hS hu hy ((filter_subset _ W).trans (filter_subset _ _))
      (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2)
  change (∑ x ∈ U \ Y, F x) * _ ≤ A * _
  rw [← he, ← sum_fiberwise_of_maps_to hi F, Finset.sum_mul]
  have hb := sum_le_card_nsmul _ _ _ hh
  rw [smul_eq_mul] at hb
  apply hb.trans
  rw [Config.tax, mul_left_comm A]
  exact Nat.mul_le_mul_right _ (patterns T s Y W hm)

theorem joint_tail (h : Far T S s) (hc : Curve c.limit g) (hp : 2 < p)
    (hT : Loaded B T) (hS : Loaded B S) (hu : Input T S s U) (t z : Tape p) (m : ℕ) :
    (heavy U (stock B) (Pass T S s g t z) m).card * (p^(s/2))^m ≤
      (stock B).card * (c.tax m)^m :=
  heavy_bound fun _ hy hm => one_more h hc hp hT hS hu hy hm t z

end Erdos749.Canopy
