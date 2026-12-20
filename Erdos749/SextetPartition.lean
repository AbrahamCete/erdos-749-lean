import Erdos749.SextetSchur

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

def group (N : ℕ) (u : ℕ × V) := (six N).filter fun X => label X = u
def block (N n : ℕ) (U : V) := (six N).filter fun X => extra n X = U

lemma block_iff : X ∈ block N n U ↔ X ∈ six N ∧ extra n X = U := mem_filter
lemma block_small (N n U) : block N n U ⊆ six N := filter_subset _ _

lemma within (N : ℕ) (u : ℕ × V) : group N u ⊆ block N u.1 u.2 := by
  intro X hx
  obtain ⟨hm,rfl⟩ := mem_filter.mp hx
  exact block_iff.mpr ⟨hm,rfl⟩

lemma assigned {u : ℕ × V} (hu : u ∈ (six N).image label) :
    u.1 < 2*N+1 ∧ u.2 ∈ six N := by
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
  exact ⟨labels_small (small_iff.mp hx).1,small_sub hx (extra_sub _ _)⟩

lemma class_sum (f : V → V → ℝ) (N : ℕ) :
    (∑ u ∈ (six N).image label, ∑ X ∈ group N u, ∑ Y ∈ group N u, f X Y) =
      ∑ X ∈ six N, ∑ Y ∈ six N, if label Y = label X then f X Y else 0 := by
  have hh (X) (hx : X ∈ six N) : label X ∈ (six N).image label := mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun u _ => sum_congr rfl fun X hx => ?_
  rw [(mem_filter.mp hx).2,← sum_filter]
  rfl

lemma same_or_burn (hr : 12 ≤ R) (hs : range N ⊆ S) (hx : X ∈ six N) (hy : Y ∈ six N)
    (b : M) (a : Coin) :
    (if label Y = label X then b X*b Y*matrix a R S X Y else 0) ≤
      b X*b Y*matrix a R S X Y +
      (|b X*b Y| * hot a R S X Y + |b Y*b X| * hot a R S Y X) := by
  have h1 := mul_nonneg (abs_nonneg (b X*b Y)) (hot_nn a R S X Y)
  have h2 := mul_nonneg (abs_nonneg (b Y*b X)) (hot_nn a R S Y X)
  split
  · exact le_add_of_nonneg_right (add_nonneg h1 h2)
  next hne =>
    by_cases hz : matrix a R S X Y = 0
    · simpa only [hz,mul_zero,zero_add] using add_nonneg h1 h2
    have hu := neg_le_abs (b X*b Y*matrix a R S X Y)
    rw [abs_mul] at hu
    by_cases hb : Burn X (Y \ X)
    · rw [show hot a R S X Y = _ from ite_eq_left hb]
      linarith
    have hh : Burn Y (X \ Y) := by
      by_contra ht
      apply hne
      have h : Normal X Y := ⟨(small_iff.mp hx).2,(small_iff.mp hy).2,ht,hb⟩
      exact (h.same (reflected_row hr hs hx hy hz)
        (reflected_row hr hs hy hx (by rwa [symmetric]))).symm
    rw [show hot a R S Y X = _ from ite_eq_left hh,symmetric a R S Y X,mul_comm (b Y) (b X)]
    linarith

lemma Credit.compare (h : Credit a N R K τ) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (b : M) :
    (∑ u ∈ (six N).image label, Mosaic.E a R S (poly a (group N u) b ^ 2)) ≤
      Mosaic.E a R S (poly a (six N) b ^ 2) + 2*τ*K^7*norm2 a (six N) b := by
  simp_rw [sq,gram_eq]
  rw [class_sum (fun X Y => b X*b Y*matrix a R S X Y)]
  apply le_trans (sum_le_sum fun X hx => sum_le_sum fun Y hy =>
    same_or_burn hr hs hx hy b a)
  simp only [sum_add_distrib]
  apply add_le_add_right
  conv_lhs => rhs; rw [sum_comm]
  linarith [h.priced hs b]

def mask (C : Finset V) (b : M) : M := fun X => if X ∈ C then b X else 0

lemma mask_eq {G : Finset V} (h : C ⊆ G) (a : Coin) (b : M) :
    poly a G (mask C b) = poly a C b ∧ norm2 a G (mask C b) = norm2 a C b := by
  have he : G ∩ C = C := inter_eq_right.mpr h
  unfold poly norm2 mask
  constructor
  · simp [he,ite_smul]
  · simp [ite_pow,he]

/-- It suffices to prove a uniform lower bound on enlarged blocks, which are
subspaces of genuine single-target observables before centring. -/
theorem Credit.assemble (h : Credit a N R K τ) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hc : ∀ n < 2*N+1, ∀ U ∈ six N, ∀ b : M,
      2*τ*K^7 * norm2 a (block N n U) b ≤ Mosaic.E a R S (poly a (block N n U) b ^ 2))
    (b : M) : 0 ≤ Mosaic.E a R S (poly a (six N) b ^ 2) := by
  have hg (u) (hu : u ∈ (six N).image label) :
      2*τ*K^7 * norm2 a (group N u) b ≤ Mosaic.E a R S (poly a (group N u) b ^ 2) := by
    obtain ⟨hn,hU⟩ := assigned hu
    obtain ⟨h1,h2⟩ := mask_eq (within N u) a b
    simpa only [h1,h2] using hc _ hn _ hU (mask (group N u) b)
  have hh := (sum_le_sum hg).trans (h.compare hr hs b)
  rw [← Finset.mul_sum] at hh
  have hj : ∑ u ∈ (six N).image label, norm2 a (group N u) b = norm2 a (six N) b :=
    sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem label hx) _
  rw [hj] at hh
  linarith

lemma Size.compare (h : Size a N σ K) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (ht : 0 < τ) (hσ : σ ≤ τ^2) (b : M) :
    (∑ u ∈ (six N).image label, Mosaic.E a R S (poly a (group N u) b ^ 2)) ≤
      Mosaic.E a R S (poly a (six N) b ^ 2) + 2*τ*K^7*norm2 a (six N) b :=
  (h.credit hr ht hσ).compare hr hs b

theorem Size.assemble (h : Size a N σ K) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (ht : 0 < τ) (hσ : σ ≤ τ^2)
    (hc : ∀ n < 2*N+1, ∀ U ∈ six N, ∀ b : M,
      2*τ*K^7 * norm2 a (block N n U) b ≤ Mosaic.E a R S (poly a (block N n U) b ^ 2))
    (b : M) : 0 ≤ Mosaic.E a R S (poly a (six N) b ^ 2) :=
  (h.credit hr ht hσ).assemble hr hs hc b

end Erdos749.Moment.Sextet
