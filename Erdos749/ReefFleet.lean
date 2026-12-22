import Erdos749.ReefBuoyancy

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

def sheet (m j : ℕ) := period m j * period m j
def breadth (m : ℕ) : List ℕ → ℕ
  | [] => 1
  | j::L => sheet m j * breadth m L

def rack (m : ℕ) (P : ℕ → Finset ℕ) (S : Finset ℕ) : List ℕ → Finset ℕ
  | [] => S
  | j::L => stack (sheet m j) (P j) (rack m P S L)

def Supply (m : ℕ) (P : ℕ → Finset ℕ) (j : ℕ) :=
  Sits (sheet m j) (P j) ∧ Complete (sheet m j) (P j) ∧
  Sound (sheet m j) (P j) 16384

def Eligible (k t j : ℕ) := 0 < j ∧ j ∣ t ∧ k*j ≤ t

variable {e : Register t n} {ht : 0 < t} {P : Finset (Fin n) → Finset ℕ}
    {U : Bool → Fin n → Finset ℕ} {L : Layout n} {J : List ℕ}

lemma translate (h : Bill (Small e k) L) :
    ∃ J : List ℕ, (∀ j ∈ J, Eligible k t j) ∧ L = J.map (island e) := by
  induction L with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons I L ih =>
    obtain ⟨j,hj,hd,hs,rfl⟩ := h I List.mem_cons_self
    obtain ⟨J,he,rfl⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨j::J,?_,rfl⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨hj,hd,hs⟩
    · exact he _ hi

lemma island_full (e : Register t n) : island e t = univ := by
  ext i; simp [includes,frequency]

lemma insert_rack (hg : Fine (wheel ht e) B) (hm : 0 < m)
    (h : ∀ j ∈ J, 0 < j ∧ j ∣ t) (P : Finset (Fin n) → Finset ℕ) (S : Finset ℕ) :
    girth ((wheel ht e).radix m) (J.map (island e)) = breadth m J ∧
    insertPanels ((wheel ht e).radix m) P S (J.map (island e)) =
      rack m (P ∘ island e) S J := by
  induction J with
  | nil => exact ⟨girth_nil _,rfl⟩
  | cons j J ih =>
    obtain ⟨hj,hd⟩ := h j List.mem_cons_self
    obtain ⟨hg',hr⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [List.map_cons,girth_cons,hg',insertPanels,hr,size,island_span hg hm hj hd]
    exact ⟨rfl,rfl⟩

lemma supply_at (hg : Fine (wheel ht e) B) (hm : 0 < m)
    (h : Atlas (m*(2*t)) ((wheel ht e).radix m) K D U P) (hj : 0 < j) (hd : j ∣ t) :
    Supply m (P ∘ island e) j := by
  have hh := h.panels (island e j)
  rw [Receiving,size,island_span hg hm hj hd] at hh
  exact hh (ordinary_period hm hj hd)

lemma list_of (hg : Fine (wheel ht e) B) (hm : 0 < m)
    (h : ∀ j ∈ J, 0 < j ∧ j ∣ t) :
    OrdinaryList (m*(2*t)) ((wheel ht e).radix m) (J.map (island e)) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hh,hd⟩ := h j hj
  rw [island_span hg hm hh hd]
  exact ordinary_period hm hh hd

end Erdos749.Reef
