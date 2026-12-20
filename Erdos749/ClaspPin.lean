import Erdos749.ClaspSandwich

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Clasp

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}


/-- The indicator that all of e are present and all of f are absent. -/
def pin (e f : V) : M := fun F => if e ⊆ F ∧ Disjoint f F then 1 else 0

lemma pin_one (e : V) (i : ℕ) :
    pin e {i} = Marked.test e - Marked.test (insert i e) := by
  funext F
  by_cases h : i ∈ F <;> simp [pin,Marked.test,insert_subset_iff,h]

lemma pin_two (e : V) (i j : ℕ) :
    pin e {i,j} = Marked.test e - Marked.test (insert i e) -
      Marked.test (insert j e) + Marked.test (insert i (insert j e)) := by
  funext F
  by_cases h : i ∈ F <;> by_cases k : j ∈ F <;>
    simp [pin,Marked.test,insert_subset_iff,h,k,Finset.disjoint_insert_left]

lemma pin_empty (e : V) : pin e ∅ = Marked.test e := by
  funext F
  simp [pin,Marked.test]

lemma pin_bound (h : Uniform a R δ σ ρ τ) (hd : Disjoint e f) (hf : e ∪ f ⊆ range N)
    (hc : (e ∪ f).card ≤ 2) (hl : 2*N+1 ≤ L) (b : M) :
    τ/2*wt a e*norm2 a (free N (e ∪ f)) b ≤
      Crown.law a R τ (range L) (pin e f *
        poly a (free N (e ∪ f)) b * poly a (free N (e ∪ f)) b) := by
  have hh := flank h subset_union_left hf hc hl b
  have hn := mul_nonneg (mul_nonneg (h.reserves N).frame.pos.le (wt_pos a e))
    (norm2_nn a (free N (e ∪ f)) b)
  have he (i) (hi : i ∈ f) := charge h (disjoint_right.mp hd hi)
    (insert_subset (mem_union_right e hi) subset_union_left) hf hc hl b
  have h2 := (card_le_card (subset_union_right (s₁:=e) (s₂:=f))).trans hc
  by_cases ht : f.card = 2
  · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp ht
    have h3 : insert i (insert j e) ⊆ e ∪ ({i,j} : V) :=
      insert_subset (by simp) (insert_subset (by simp) subset_union_left)
    have h4 := (mul_nonneg (mul_nonneg (h.reserves N).frame.pos.le
      (wt_pos a (insert i (insert j e)))) (norm2_nn a (free N (e ∪ {i,j})) b)).trans
      (flank h h3 hf hc hl b)
    rw [pin_two,add_mul,sub_mul,sub_mul,add_mul,sub_mul,sub_mul,map_add,map_sub,map_sub]
    linarith only [hh,hn,he i (by simp),he j (by simp),h4]
  by_cases ht' : f.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp ht'
    rw [pin_one,sub_mul,sub_mul,map_sub]
    linarith only [hh,hn,he i (by simp)]
  obtain rfl := card_eq_zero.mp (show f.card = 0 by omega)
  rw [pin_empty]
  linarith only [hn,hh]


theorem within (h : Uniform a R δ σ ρ τ) (hd : Disjoint e f) (hf : e ∪ f ⊆ range N)
    (hc : (e ∪ f).card ≤ 2) (hp : Exposure.Polynomial 5 N q) :
    0 ≤ Crown.law a R τ (range N) (q^2 * pin e f) := by
  obtain ⟨b,hb⟩ := held_basis a (e ∪ f) e hp
  have hh := pin_bound h hd hf hc le_rfl b
  rw [← Crown.projective a (range_mono (by omega : N ≤ 2*N+1))]
  have he : (fun F => (q^2 * pin e f) (range N ∩ F)) =
      pin e f * poly a (free N (e ∪ f)) b * poly a (free N (e ∪ f)) b := by
    funext F
    have hu : e ⊆ range N ∩ F ∧ Disjoint f (range N ∩ F) ↔ e ⊆ F ∧ Disjoint f F := by
      refine ⟨fun ⟨hs,hd⟩ => ⟨hs.trans inter_subset_right,disjoint_left.mpr fun i hi hg =>
        disjoint_left.mp hd hi (mem_inter.mpr ⟨hf (mem_union_right e hi),hg⟩)⟩,
        fun ⟨hs,hd⟩ => ⟨subset_inter (subset_union_left.trans hf) hs,hd.mono_right inter_subset_right⟩⟩
    by_cases hz : e ⊆ F ∧ Disjoint f F
    · obtain ⟨h1,h2⟩ := hu.mpr hz
      have h3 : range N ∩ F ∩ (e ∪ f) = e := by
        ext i
        simp only [mem_inter,mem_union]
        exact ⟨fun ⟨hg,hi⟩ => hi.resolve_right fun hj =>
          disjoint_left.mp h2 hj (mem_inter.mpr hg),fun hi => ⟨mem_inter.mp (h1 hi),Or.inl hi⟩⟩
      simp only [Pi.mul_apply,Pi.pow_apply,hb _ inter_subset_left h3,held_inter,pin,hu,hz]
      ring
    simp [pin,hu,hz]
  rw [he]
  exact (mul_nonneg (mul_nonneg (half_pos (h.reserves N).frame.pos).le (wt_pos a e))
    (norm2_nn a _ _)).trans hh

/-- All four assignments on arbitrary pairs, not just strict hits at a marked target. -/
theorem conditioned (h : Uniform a R δ σ ρ τ)
    (hc : (e ∪ f).card ≤ 2) (hp : Exposure.Polynomial 5 N q) :
    0 ≤ Crown.law a R τ (range N) (q^2 * pin e f) := by
  by_cases hh : Disjoint e f ∧ e ⊆ range N
  · have hs : f ∩ range N ⊆ f := inter_subset_left
    have ha := within h (hh.1.mono_right hs) (union_subset hh.2 inter_subset_right)
      ((card_le_card (union_subset_union (subset_refl e) hs)).trans hc) hp
    apply ha.trans
    refine le_of_eq (Crown.domain a fun F hF _ => ?_)
    have hd : Disjoint (f ∩ range N) F ↔ Disjoint f F := by
      simp only [disjoint_left]
      exact ⟨fun h i hi hiF => h (mem_inter.mpr ⟨hi,hF hiF⟩) hiF,
        fun h _ hi => h (mem_inter.mp hi).1⟩
    simp [pin,hd]
  rw [show Crown.law a R τ (range N) (q^2 * pin e f) = Crown.law a R τ (range N) 0 from
    Crown.domain a fun F hF _ => by
      have hz : ¬ (e ⊆ F ∧ Disjoint f F) :=
        fun h => hh ⟨h.2.symm.mono_left h.1,h.1.trans hF⟩
      simp [pin,hz],map_zero]

theorem marked (h : Uniform a R δ σ ρ τ) (hc : e.card ≤ 2)
    (hp : Exposure.Polynomial 5 N q) :
    0 ≤ Crown.law a R τ (range N) (q^2 * Marked.test e) := by
  rw [← pin_empty]
  exact conditioned h (by simpa) hp

end Erdos749.Moment.Clasp
