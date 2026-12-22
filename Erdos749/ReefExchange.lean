import Erdos749.ReefPassage

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

/-- Arbitrarily fine ordinary inputs, one exceptional input whose
logarithmic width is at most 1/k of the main output, and a bounded
reservoir of ordinary outputs on the same fine mesh. -/
theorem exchanger (hk : 0 < k) :
    ∃ t H : ℕ, ∃ J D : List ℕ, k ≤ t ∧
      (∀ j ∈ J, Eligible k t j) ∧ (∀ j ∈ D, Eligible k t j) ∧
      ∀ᶠ m : ℕ in atTop, ∃ Q N P S, Exchange k t m H J D Q N P S := by
  obtain ⟨t,ht,hh⟩ := many (2*(k*k))
  let e := (Fintype.equivFin (↑t.divisors : Type)).symm
  have hg := wheel_fine e ht hh
  obtain ⟨L,F,hL,hF,he⟩ := signed_layouts e ht k
  obtain ⟨J,hJ,rfl⟩ := translate hL
  obtain ⟨D,hD,rfl⟩ := translate hF
  let K := 2*(J.length+D.length+2)
  obtain ⟨H,hH⟩ := launch hg (number e) K
  have hkt : k ≤ t := calc
    k ≤ k*k := Nat.le_mul_of_pos_right _ hk
    _ ≤ 2*(k*k) := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ 2*(k*k)*t.totient := Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr ht)
    _ ≤ t := hh.le
  refine ⟨t,H^K,J,D,hkt,hJ,hD,?_⟩
  filter_upwards [hH,eventually_gt_atTop 0] with m hm hmp
  obtain ⟨U,P,ha⟩ := hm
  exact pass hg hmp hk ha hJ hD (by rw [List.map_cons,island_full];exact he) le_rfl

theorem Eligible.fine (hk : 0 < k) (hm : 0 < m) (h : Eligible k t j) :
    1 < period m j ∧ period m 1 ≤ period m j ∧ (period m j)^k ≤ period m t :=
  ⟨period_gt hm h.1,period_ge h.1,period_lt hk h.2.2⟩

lemma fleet (m : ℕ) {J : List ℕ} {P : ℕ → Finset ℕ}
    (h : ∀ j ∈ J, Supply m P j) :
    Sits (breadth m J) (rack m P {0} J) ∧
    Complete (breadth m J) (rack m P {0} J) ∧
    Sound (breadth m J) (rack m P {0} J) (16384^J.length) := by
  induction J with
  | nil =>
    rw [breadth,rack,List.length_nil,pow_zero]
    exact ⟨by simp [Sits],fun t =>
      ⟨0,by simp,0,by simp,by simp [Nat.ModEq,Nat.mod_one]⟩,sound_zero⟩
  | cons j J ih =>
    obtain ⟨hs,hc,hd⟩ := h _ List.mem_cons_self
    obtain ⟨hs',hc',hd'⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [rack,breadth,List.length_cons,pow_succ']
    exact ⟨stack_sits hs hs',hc.stack hc' hd.positive hd'.positive,hd.stack hd'⟩

lemma rack_split (m : ℕ) (J : List ℕ) (P : ℕ → Finset ℕ) (S : Finset ℕ) :
    rack m P S J = stack (breadth m J) (rack m P {0} J) S := by
  induction J with
  | nil => rw [rack,rack,breadth]; ext; simp [stack_mem]
  | cons j J ih => rw [rack,rack,breadth,stack_assoc,ih]

end Erdos749.Reef
