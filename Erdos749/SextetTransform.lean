import Erdos749.SextetCompletion

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

def raw (C : Finset V) (b : M) : M := ∑ X ∈ C, b X • Marked.test X
def change (a : Coin) (C : Finset V) (b : M) : M :=
  fun Z => ∑ X ∈ above C Z, wt a (X \ Z) * b X

lemma centred (a : Coin) (hc : C ⊆ six N) (b : M) :
    raw C b = poly a (six N) (change a C b) := by
  unfold raw poly change
  simp only [above,sum_filter,sum_smul,ite_smul,zero_smul]
  rw [sum_comm (s := six N)]
  refine sum_congr rfl fun X hx => ?_
  have hsub : X.powerset ⊆ six N :=
    fun _ hy => small_sub (hc hx) (mem_powerset.mp hy)
  rw [Quint.expand a,Finset.smul_sum]
  refine Eq.trans ?_ (sum_subset hsub ?_)
  · refine sum_congr rfl fun Y hy => ?_
    rw [smul_smul,mul_comm,ite_eq_left (mem_powerset.mp hy)]
  · intro Y _ hn
    simp [show ¬ Y ⊆ X from fun h' => hn (mem_powerset.mpr h')]

lemma centre_split (a : Coin) (hc : C ⊆ six N) (b : M) :
    raw C b = poly a C (change a C b) + poly a (six N \ C) (change a C b) := by
  rw [centred a hc]
  rw [add_comm]
  exact (sum_sdiff hc).symm

lemma basis (a : Coin) {P : M} (hp : Exposure.Polynomial 6 N P) :
    ∃ b, ∀ F ⊆ range N, P F = poly a (six N) b F := by
  obtain ⟨d,h⟩ := hp
  refine ⟨change a (six N) d, fun F hF => ?_⟩
  rw [h _ hF,← centred a (subset_refl _),raw]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

lemma cauchy (a : Coin) (C : Finset V) (Z : V) (b : M) :
    (change a C b Z)^2 ≤ (∑ X ∈ above C Z, wt a (X \ Z)) *
      ∑ X ∈ above C Z, wt a (X \ Z) * b X ^ 2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun X _ => wt_pos a _)
    (fun X _ => mul_nonneg (wt_pos a _) (sq_nonneg _))
  intro X _
  exact le_of_eq (by ring)

lemma Rates.transport {G : Finset V} (h : Rates a N σ K) (hu : U ∈ six N)
    (hg : G ⊆ six N) (he : σ = τ ∧ Disjoint G (block N n U) ∨ τ = 1) (b : M) :
    norm2 a G (change a (block N n U) b) ≤ τ*K^7*norm2 a (block N n U) b := by
  let C := block N n U
  have ht : 0 < τ := by rcases he with ⟨rfl,_⟩|rfl; exact h.pos; norm_num
  have hk := h.kp
  have h1 (Z) (hZ : Z ∈ G) :
      wt a Z * (change a C b Z)^2 ≤
        ∑ X ∈ above C Z, τ*K^6*(wt a X * b X ^ 2) := by
    have hm : σ = τ ∧ Z ∉ block N n U ∨ τ = 1 := by
      rcases he with ⟨rfl,he⟩|rfl
      · exact Or.inl ⟨rfl,disjoint_left.mp he hZ⟩
      exact Or.inr rfl
    apply (mul_le_mul_of_nonneg_left (cauchy a C Z b) (wt_pos a Z)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (h.complete hu (hg hZ) hm) (show 0 ≤ ∑ X ∈ above C Z, wt a (X \ Z) * b X ^ 2 from
        sum_nonneg fun X _ => mul_nonneg (wt_pos a _) (sq_nonneg _))) (wt_pos a Z)).trans
    rw [Finset.mul_sum,Finset.mul_sum]
    refine le_of_eq (sum_congr rfl fun X hX => ?_)
    have hx : wt a (X \ Z) * wt a Z = wt a X := prod_sdiff (above_iff.mp hX).2
    rw [← hx]
    ring
  apply (sum_le_sum h1).trans
  rw [turnover (C := C) (G := G) (fun _ X => τ*K^6*(wt a X * b X ^ 2)),norm2,Finset.mul_sum]
  refine sum_le_sum fun X hX => ?_
  have h2 := below_card (block_small N n U hX) G
  have h3 : ((below G X).card : ℝ) ≤ K := by
    have hh : ((below G X).card : ℝ) ≤ 64 := by exact_mod_cast h2
    linarith [h.large]
  have hw := wt_pos a X
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right h3 (show 0 ≤ τ*K^6*(wt a X * b X ^ 2) by positivity)).trans
  exact le_of_eq (by ring)

lemma Size.transport {G : Finset V} (h : Size a N σ K) (hu : U ∈ six N)
    (hg : G ⊆ six N) (he : σ = τ ∧ Disjoint G (block N n U) ∨ τ = 1) (b : M) :
    norm2 a G (change a (block N n U) b) ≤ τ*K^7*norm2 a (block N n U) b :=
  h.rates.transport hu hg he b

end Erdos749.Moment.Sextet
