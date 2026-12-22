import Erdos749.ReefFleet

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

/-- Four mixed contacts. No estimate between nonadjacent terms is assumed. -/
def Passage (R : ℕ) (X Y : Finset ℕ) (B : ℕ) :=
  ∃ W A D, Sits R W ∧ Trip R W A X B ∧ Trip R W D Y B

variable {ρ : Fin n → ℕ} {U : Bool → Fin n → Finset ℕ}
    {P : Finset (Fin n) → Finset ℕ} {L F : Layout n}

lemma Atlas.walk_both (h : Atlas a ρ K H U P)
    (hL : L.length ≤ K/2) (hF : F.length ≤ K/2) (hc : census L = census F) :
    Passage (girth ρ L) (landing ρ U P a L) (landing ρ U P a F) (H^K) := by
  obtain ⟨hl,ht⟩ := h.swing L (fun i => (census_limit L i).trans (by omega))
  obtain ⟨_,hu⟩ := h.swing F (fun i => (census_limit F i).trans (by omega))
  rw [girth,←hc] at hu
  exact ⟨_,_,_,hl,ht.weaken (Nat.pow_le_pow_right h.positive (by omega)),
    hu.weaken (Nat.pow_le_pow_right h.positive (by omega))⟩

lemma Atlas.tip (h : Atlas a ρ K H U P) (I : Finset (Fin n)) (hk : 2 ≤ K) :
    Sits (size ρ I) (landing ρ U P a [I]) ∧ Sound (size ρ I) (landing ρ U P a [I]) (H^K) := by
  obtain ⟨_,hu⟩ := h.swing [I] (fun i => (census_limit [I] i).trans hk)
  rw [girth_single] at hu
  exact ⟨hu.final,hu.stop.weaken (Nat.pow_le_pow_right h.positive (by simp;omega))⟩

structure Exchange (k t m H : ℕ) (J D : List ℕ) (Q N : ℕ)
    (P : ℕ → Finset ℕ) (S : Finset ℕ) : Prop where
  extra : 0 < Q
  small : Q^k ≤ period m t
  incoming : N = breadth m J * (Q*Q)
  outgoing : N = sheet m t * breadth m D
  ordinary : ∀ j ∈ t::(J++D), Supply m P j
  special : Sits (Q*Q) S ∧ Sound (Q*Q) S H
  patch : Passage N (rack m P S J) (rack m P {0} (t::D)) H

variable {ht : 0 < t} {e : Register t n} {J D : List ℕ}
theorem pass (hg : Fine (wheel ht e) (k*k)) (hm : 0 < m) (hk : 0 < k)
    (h : Atlas (m*(2*t)) ((wheel ht e).radix m) K H U P)
    (hJ : ∀ j ∈ J, Eligible k t j) (hD : ∀ j ∈ D, Eligible k t j)
    (hc : census ((J.map (island e))++[reef e k]) = census ((t::D).map (island e)))
    (hs : 2*(J.length+D.length+2) ≤ K) :
    ∃ Q N Z S, Exchange k t m (H^K) J D Q N Z S := by
  let L := J.map (island e)
  let F := (t::D).map (island e)
  let ρ := (wheel ht e).radix m
  let I := reef e k
  let a := m*(2*t)
  let S := landing ρ U P a [I]
  have hl : (L++[I]).length ≤ K/2 := by simp [L]; omega
  have hf : F.length ≤ K/2 := by simp [F];omega
  have hj (j) (hj : j ∈ J) : 0 < j ∧ j ∣ t := ⟨(hJ _ hj).1,(hJ _ hj).2.1⟩
  have hd (j) (hj : j ∈ t::D) : 0 < j ∧ j ∣ t := by
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ⟨ht,dvd_rfl⟩
    · exact ⟨(hD _ hj).1,(hD _ hj).2.1⟩
  obtain ⟨hg1,hr1⟩ := insert_rack hg hm hj P S
  obtain ⟨hg2,hr2⟩ := insert_rack hg hm hd P {0}
  refine ⟨circumference ρ I,girth ρ (L++[I]),P ∘ island e,S,
    circumference_pos _ _ h.rad,small_reefs hg hm hk,?_,?_,?_,
    h.tip I (by omega),?_⟩
  · rw [girth_append,girth_single,show girth ρ L = _ from hg1];rfl
  · rw [girth,hc,← girth.eq_def,hg2];rfl
  · intro j hj'
    rcases List.mem_cons.mp hj' with rfl|hj'
    · exact supply_at hg hm h ht dvd_rfl
    rcases List.mem_append.mp hj' with hq|hq
    · exact supply_at hg hm h (hJ _ hq).1 (hJ _ hq).2.1
    · exact supply_at hg hm h (hD _ hq).1 (hD _ hq).2.1
  · have hh := h.walk_both hl hf hc
    rw [approach U P (list_of hg hm hj),arrive U P (list_of hg hm hd)] at hh
    rwa [←hr1,←hr2]

end Erdos749.Reef
