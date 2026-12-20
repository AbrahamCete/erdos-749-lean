import Erdos749.QuintDominate

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

open Localize Exposure

variable {X Y S T A : V} {n L d : ℕ} (a : Coin) {P : M}

lemma vanish (hg : ¬T ⊆ S) : psi a S (Marked.test T) = 0 := by
  rw [← map_zero (psi a S)]
  apply cong
  intro F hF
  exact ite_eq_right (fun g => hg (Subset.trans g hF))

lemma inherit_test (S) (ht : T.card ≤ 8) :
    psi a S (Marked.test T) = Octa.E a S (Marked.test T) := by
  by_cases hh : T ⊆ S
  · rw [read a hh,unchanged a (by omega : T.card ≤ 9),agrees a ht,Octa.read a hh]
  rw [vanish a hh,← map_zero (Octa.E a S)]
  apply Octa.cong
  intro F hF
  exact (ite_eq_right (fun g => hh (Subset.trans g hF))).symm

structure Like (a : Coin) (L : ℕ) (ψ : M →ₗ[ℝ] ℝ) : Prop where
  respects : ∀ {f g}, (∀ F ⊆ range L, f F = g F) → ψ f = ψ g
  small : ∀ {T : V}, T.card ≤ 8 → ψ (Marked.test T) = Octa.E a (range L) (Marked.test T)

lemma like (L) : Like a L (psi a (range L)) :=
  ⟨cong a,fun ht => inherit_test a _ ht⟩

variable {a : Coin} {ψ : M →ₗ[ℝ] ℝ}

lemma Like.inherit_square (hw : Like a L ψ) (hp : Exposure.Polynomial d L P) (ht : 2*d + T.card ≤ 8) :
    ψ (P^2 * Marked.test T) = Octa.E a (range L) (P^2 * Marked.test T) := by
  obtain ⟨b,hb⟩ := hp
  let B := (range L).powerset.filter fun X => X.card ≤ d
  let f := ∑ X ∈ B, b X • Marked.test X
  have he (F : V) (hF : F ⊆ range L) :
      (P^2 * Marked.test T) F = (f^2 * Marked.test T) F := by
    simp only [Pi.mul_apply,Pi.pow_apply,hb _ hF,f,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [hw.respects he,Octa.cong a he,sq]
  unfold f
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum]
  refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
  have hd : (X ∪ Y ∪ T).card ≤ 8 := by
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    have := card_union_le X Y
    have := card_union_le (X ∪ Y) T
    omega
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,test_mul,
    test_mul,map_smul,map_smul,map_smul,map_smul,union_comm Y X,hw.small hd]

lemma Like.inherit_plain (hw : Like a L ψ) (hp : Exposure.Polynomial d L P) (hd : d ≤ 4) :
    ψ (P^2) = Octa.E a (range L) (P^2) := by
  have he : Marked.test ∅ = 1 := by ext; simp [Marked.test]
  simpa only [he,mul_one] using hw.inherit_square (T := ∅) hp (by simp;omega)

lemma Like.inherit_strict (hw : Like a L ψ) (hp : Exposure.Polynomial 3 L P) (n) :
    ψ (P^2 * strict n) = Octa.E a (range L) (P^2 * strict n) := by
  have he (F : V) (hF : F ⊆ range L) :
      (P^2 * strict n) F = (P^2 * active n (eligible n L)) F := by
    rw [Pi.mul_apply,Pi.mul_apply,read_strict n hF]
  rw [hw.respects he,Octa.cong a he,active,Finset.mul_sum,map_sum,map_sum]
  exact sum_congr rfl fun _ hi => hw.inherit_square hp (by rw [(frame n L).size hi])

lemma Like.inherit_diag (hw : Like a L ψ) (hp : Exposure.Polynomial 3 L P) (n) :
    ψ (P^2 * Shield.D n) = Octa.E a (range L) (P^2 * Shield.D n) := by
  by_cases hh : n%2=0
  · have he : Shield.D n = Marked.test {n/2} := by
      ext F
      simp only [Shield.D,Moment.diag,hh,true_and,Marked.test,singleton_subset_iff]
      split <;> norm_num
    rw [he,hw.inherit_square hp (by simp)]
  have he : Shield.D n = 0 := by ext; simp [Shield.D,Moment.diag,hh]
  rw [he,mul_zero,map_zero,map_zero]

lemma Like.inherit_marked (hw : Like a L ψ) {f : M} (hf : MarkedPoly n L f) :
    ψ f = Octa.E a (range L) f := by
  obtain ⟨b,hb⟩ := hf
  let B := (range L).powerset.filter (Allowed n L)
  let g := ∑ X ∈ B, b X • Marked.test X
  have he (F : V) (hF : F ⊆ range L) : f F = g F := by
    simp only [hb _ hF,g,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [hw.respects he,Octa.cong a he]
  unfold g
  rw [map_sum,map_sum]
  refine sum_congr rfl fun X hx => ?_
  obtain ⟨U,hu,T,ht,rfl,hc⟩ := (mem_filter.mp hx).2
  rw [map_smul,map_smul,hw.small (by
    rw [combine_card hu hu ht]
    rcases hc with h|⟨h,rfl⟩
    · omega
    · simp [h])]

end Erdos749.Moment.Quint
