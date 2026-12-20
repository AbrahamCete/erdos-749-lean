import Erdos749.QuintClose

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

variable {X Y S T : V} {n i : ℕ} (a : Coin)

def wick (X : V) : M := fun F => ∏ i ∈ X, (bit F i - a.p i)

def psi (S : V) : M →ₗ[ℝ] ℝ where
  toFun f := ∑ F ∈ S.powerset, Marked.invert S (closed a) F * f F
  map_add' := by intros; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma cong {f g : M} (h : ∀ F ⊆ S, f F = g F) : psi a S f = psi a S g :=
  sum_congr rfl fun F hF => by rw [h _ (mem_powerset.mp hF)]

lemma read (h : X ⊆ S) : psi a S (Marked.test X) = closed a X := Marked.marginal h _

lemma expand (X : V) :
    Marked.test X = ∑ Y ∈ X.powerset, wt a (X \ Y) • wick a Y := by
  ext F
  have he : Marked.test X F = ∏ i ∈ X, bit F i := by
    by_cases h : X ⊆ F
    · rw [Marked.test,ite_eq_left h]
      exact (prod_eq_one fun i hi => by rw [bit,ite_eq_left (h hi)]).symm
    · obtain ⟨i,hi,hu⟩ := not_subset.mp h
      rw [Marked.test,ite_eq_right h,prod_eq_zero hi (by simp [bit,hu])]
  rw [he]
  have h := prod_add (fun i => bit F i - a.p i) a.p X
  simp only [sub_add_cancel] at h
  rw [h]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,wick,wt,mul_comm]

lemma centre (h : X ⊆ S) (hc : X.card ≤ 10) : psi a S (wick a X) = wt a X * adjusted X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have g := read a h
    rw [expand a,map_sum,closed,ite_eq_left hc,Finset.mul_sum] at g
    simp only [map_smul,smul_eq_mul] at g
    have hx : X ∈ X.powerset := mem_powerset.mpr (subset_refl _)
    rw [← sum_erase_add _ _ hx,← sum_erase_add _ (fun F => wt a X * adjusted F) hx,
      show wt a (X \ X) = 1 by simp [wt],one_mul] at g
    have he : (∑ Y ∈ X.powerset.erase X, wt a (X \ Y) * psi a S (wick a Y)) =
        ∑ Y ∈ X.powerset.erase X, wt a X * adjusted Y := by
      refine sum_congr rfl fun Y hy => ?_
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      have hs := mem_powerset.mp hy
      rw [ih Y ⟨hs, fun q => hne (Subset.antisymm hs q)⟩ (hs.trans h) ((card_le_card hs).trans hc),← mul_assoc]
      exact congrArg (· * adjusted Y) (prod_sdiff hs)
    rw [he] at g
    exact add_left_cancel g

def five (S : V) := S.powerset.filter fun X => X.card ≤ 5
def fsum (S : V) (b : M) := ∑ X ∈ five S, b X • wick a X

lemma mem_five : X ∈ five S ↔ X ⊆ S ∧ X.card ≤ 5 := by simp [five]

lemma basis {P : M} (hp : Exposure.Polynomial 5 n P) :
    ∃ b, ∀ F ⊆ range n, P F = fsum a (range n) b F := by
  obtain ⟨d,h⟩ := hp
  let c := fun X Y : V => if Y ⊆ X then d X * wt a (X \ Y) else 0
  let S := range n
  have he (X : V) (hx : X ∈ five S) :
      d X • Marked.test X = ∑ Y ∈ five S, c X Y • wick a Y := by
    have hh : X.powerset ⊆ five S := by
      intro Y hY
      have hY := mem_powerset.mp hY
      obtain ⟨h₁,h₂⟩ := mem_five.mp hx
      exact mem_five.mpr ⟨hY.trans h₁,(card_le_card hY).trans h₂⟩
    rw [expand a,Finset.smul_sum]
    refine Eq.trans ?_ (sum_subset (f := fun Y => c X Y • wick a Y) hh ?_)
    · refine sum_congr rfl fun Y hY => ?_
      rw [smul_smul]
      simp [c,mem_powerset.mp hY]
    · intro Y _ hn
      simp [c,show ¬Y ⊆ X from fun h' => hn (mem_powerset.mpr h')]
  refine ⟨fun Y => ∑ X ∈ five S, c X Y, fun F hF => ?_⟩
  have hg := sum_congr (s₁ := five S) (s₂ := five S) rfl he
  rw [sum_comm (s := five S) (t := five S)] at hg
  rw [h _ hF,fsum]
  simp only [Finset.sum_smul]
  rw [← hg]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

end Erdos749.Moment.Quint
