import Erdos749.AtollShore

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Atoll
open Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

/-- The two bulk products can have very different numbers of cells.
Only the two much shorter tail patches depend on the layout. -/
structure Swap (k t r m B : ℕ) (J : List ℕ) (L D N : ℕ)
    (P : ℕ → Finset ℕ) (X Y : Finset ℕ) : Prop where
  low : L^k ≤ sheet m t ^ r
  high : D^k ≤ sheet m t ^ r
  left : N = breadth m J * L
  right : N = sheet m t ^ r * D
  ordinary : ∀ j ∈ t::J, Supply m P j
  extra : Sits L X ∧ Sound L X B
  reserve : Sits D Y ∧ Sound D Y B
  patch : Passage N (rack m P X J) (rack m P Y (List.replicate r t)) B

lemma breadth_repeat (m t r : ℕ) : breadth m (List.replicate r t) = sheet m t ^ r := by
  induction r with
  | zero => simp [breadth]
  | succ r ih => rw [List.replicate_succ,breadth,ih,pow_succ']

variable {e : Register t n} {J : List ℕ} {I O : Layout n}
    {U : Bool → Fin n → Finset ℕ} {P : Finset (Fin n) → Finset ℕ}
    {ρ : Fin n → ℕ} {ht : 0 < t}

lemma tail (h : Atlas a ρ K H U P) (hI : I.length ≤ K/2) :
    Sits (girth ρ I) (landing ρ U P a I) ∧
    Sound (girth ρ I) (landing ρ U P a I) (H^K) := by
  obtain ⟨_,hu⟩ := h.swing I (fun i => (census_limit I i).trans (by omega))
  exact ⟨hu.final,hu.stop.weaken (Nat.pow_le_pow_right h.positive (by omega))⟩

lemma incoming (hg : Fine (wheel ht e) B) (hm : 0 < m)
    (h : ∀ j ∈ J, 0 < j ∧ j ∣ t) (I : Layout n) (U : Bool → Fin n → Finset ℕ)
    (P : Finset (Fin n) → Finset ℕ) :
    let ρ := (wheel ht e).radix m
    let a := m*(2*t)
    let L := J.map (island e)++I
    girth ρ L = breadth m J * girth ρ I ∧
      landing ρ U P a L = rack m (P ∘ island e) (landing ρ U P a I) J := by
  have hh := insert_rack hg hm h P (landing ((wheel ht e).radix m) U P (m*(2*t)) I)
  dsimp only
  rw [girth_append,hh.1,approach U P (list_of hg hm h),hh.2]
  exact ⟨rfl,rfl⟩

theorem Plan.pass (p : Plan k t r e J I O) (hm : 0 < m)
    (h : Atlas (m*(2*t)) ((wheel ht e).radix m) K H U P)
    (hs : 2*(J.length+I.length+r+O.length) ≤ K) :
    ∃ L D N Z X Y, Swap k t r m (H^K) J L D N Z X Y := by
  let ρ := (wheel ht e).radix m
  let a := m*(2*t)
  let A := J.map (island e)++I
  let C := (List.replicate r t).map (island e)++O
  have hg := wheel_fine (k := 0) e ht (by simpa)
  have hl : A.length ≤ K/2 := by simp [A];omega
  have hr : C.length ≤ K/2 := by simp [C];omega
  have hj (j) (hj : j ∈ J) : 0 < j ∧ j ∣ t := ⟨(p.eligible _ hj).1,(p.eligible _ hj).2.1⟩
  have hd (j) (hj : j ∈ List.replicate r t) : 0 < j ∧ j ∣ t := by
    rw [(List.mem_replicate.mp hj).2];exact ⟨ht,dvd_rfl⟩
  obtain ⟨hi,hi'⟩ := incoming hg hm hj I U P
  obtain ⟨ho,ho'⟩ := incoming hg hm hd O U P
  rw [breadth_repeat] at ho
  refine ⟨girth ρ I,girth ρ O,girth ρ A,P ∘ island e,landing ρ U P a I,landing ρ U P a O,
    span _ ht hm p.low,span _ ht hm p.high,hi,?_,?_,tail h (by omega),tail h (by omega),?_⟩
  · have hh : girth ρ A = girth ρ C := congrArg (Reef.volume ρ) p.balanced
    exact hh.trans ho
  · intro j hj'
    rcases List.mem_cons.mp hj' with rfl|hj'
    · exact supply_at hg hm h ht dvd_rfl
    · exact supply_at hg hm h (hj _ hj').1 (hj _ hj').2
  · rw [←hi',←ho']
    exact h.walk_both hl hr p.balanced

end Erdos749.Atoll
