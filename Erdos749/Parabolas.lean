import Erdos749.SquareClass

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets.Lift

variable {p : ℕ} [Fact p.Prime]

/-!
Modular basis of Chen/Bhalla type. We use the quadratic value as the
low digit so there are at most six elements per row of length 2p.
-/

structure Slopes (p : ℕ) [Fact p.Prime] where
  T : Finset (ZMod p)
  card : T.card ≤ 3
  regular : ∀ a ∈ T, ∀ b ∈ T, a+b ≠ 0
  cover : ∀ x y : ZMod p, ∃ a ∈ T, ∃ b ∈ T, ∃ u v : ZMod p, u+v=x ∧ a*u^2+b*v^2=y

lemma parabola_cover (hp : 7 < p) {m : ZMod p} (hm : ¬IsSquare m) (ha : m+1 ≠ 0)
    (x y : ZMod p) :
    let T : Finset (ZMod p) := {m+1,m*(m+1),2*m}
    ∃ a ∈ T, ∃ b ∈ T, ∃ u v : ZMod p, u+v=x ∧ a*u^2+b*v^2=y := by
  dsimp only
  rcases square_dichotomy hp hm (y-m*x^2) with ⟨t,ht⟩ | ⟨t,ht⟩
  · refine ⟨m+1,by simp,m*(m+1),by simp,(m*x+t)/(m+1),(x-t)/(m+1),?_,?_⟩
    · field_simp
      ring
    · rw [show y = t^2 + m*x^2 from (sub_eq_iff_eq_add).mp ht]
      field_simp
      ring
  · have := two_nz hp
    refine ⟨2*m,by simp,2*m,by simp,(x+t)/2,(x-t)/2,?_,?_⟩
    · field_simp
      ring
    · rw [show y = m*t^2 + m*x^2 from (sub_eq_iff_eq_add).mp ht]
      field_simp
      ring

theorem slopes_exist (hp : 7 < p) : Nonempty (Slopes p) := by
  obtain ⟨m,hm,ha,h₁,h₂⟩ := admissible hp
  have hn : m ≠ 0 := fun h => hm (h.symm ▸ IsSquare.zero)
  have ht := two_nz hp
  have hb := mul_ne_zero hn ha
  have hc := mul_ne_zero ht hn
  have hh (a : ZMod p) (h : a ≠ 0) : a+a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero ht h
  have hab : m+1 + m*(m+1) ≠ 0 := by
    rw [show m+1 + m*(m+1) = (m+1)^2 by ring]
    exact pow_ne_zero _ ha
  have hac : m+1 + 2*m ≠ 0 := by rw [show m+1 + 2*m = 3*m+1 by ring]; exact h₁
  have hbc : m*(m+1) + 2*m ≠ 0 := by
    rw [show m*(m+1) + 2*m = m*(m+3) by ring]
    exact mul_ne_zero hn h₂
  refine ⟨⟨{m+1,m*(m+1),2*m},?_,?_,parabola_cover hp hm ha⟩⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
  · intro a ha' b hb'
    simp only [mem_insert,mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact hh _ ha
    · exact hab
    · exact hac
    · rw [add_comm]; exact hab
    · exact hh _ hb
    · exact hbc
    · rw [add_comm]; exact hac
    · rw [add_comm]; exact hbc
    · exact hh _ hc

/-- After completing the square each ordered pair of slopes contributes
at most two choices of the first abscissa. -/
lemma two_roots {a b : ZMod p} (h : a+b ≠ 0) (x y : ZMod p) :
    (univ.filter (fun u : ZMod p => a*u^2 + b*(x-u)^2 = y)).card ≤ 2 := by
  apply le_trans _ (square_few ((a+b)*y - a*b*x^2))
  refine card_le_card_of_injOn (fun u => (a+b)*u-b*x) ?_ ?_
  · intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← (mem_filter.mp hu).2]
    ring
  · intro u _ v _ he
    exact mul_left_cancel₀ h (sub_left_inj.mp he)

end Erdos749.Packets.Lift
