import Erdos749.ReefLaunch

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

abbrev Layout (n : ℕ) := List (Finset (Fin n))

def census : Layout n → Fin n → ℕ
  | [] => fun _ => 0
  | I::L => pairUp I (census L)

theorem census_cnt (I : Finset (Fin n)) (L : Layout n) (i : Fin n) :
    census (I::L) i = census L i + if i ∈ I then 2 else 0 := by
  by_cases hi : i ∈ I <;> simp [census,pairUp,bump,hi]

lemma census_even (L : Layout n) (i : Fin n) : census L i % 2 = 0 := by
  induction L with
  | nil => rfl
  | cons I L ih => rw [census_cnt]; split <;> omega

lemma census_limit (L : Layout n) (i : Fin n) : census L i ≤ 2*L.length := by
  induction L with
  | nil => simp [census]
  | cons I L ih => rw [census_cnt,List.length_cons];split <;> omega

lemma census_append (L D : Layout n) (i : Fin n) :
    census (L++D) i = census L i + census D i := by
  induction L with
  | nil => simp [census]
  | cons I L ih =>
    rw [List.cons_append,census_cnt,census_cnt,ih];omega

variable (ρ : Fin n → ℕ) (U : Bool → Fin n → Finset ℕ)
    (P : Finset (Fin n) → Finset ℕ)

def girth (L : Layout n) := volume ρ (census L)
def insertPanels (S : Finset ℕ) : Layout n → Finset ℕ
  | [] => S
  | I::L => stack (size ρ I) (P I) (insertPanels S L)
def center (e : Fin n → ℕ) := clipTo (volume ρ e) (yard ρ U e)

def middle : Layout n → Finset ℕ
  | [] => {0}
  | I::L => stack (size ρ I) (clean ρ U I (census L)) (middle L)

def landing (a : ℕ) : Layout n → Finset ℕ
  | [] => {0}
  | I::L => stack (size ρ I)
      (if Ordinary a (circumference ρ I) then P I else clean ρ U I (census L))
      (landing a L)

lemma girth_nil : girth ρ [] = 1 := by simp [girth,census,volume]
lemma girth_cons (I : Finset (Fin n)) (L : Layout n) :
    girth ρ (I::L) = size ρ I * girth ρ L := by
  rw [girth,census,pairUp,volume_bump,volume_bump,size,mul_assoc]
  rfl

lemma girth_append (L D : Layout n) :
    girth ρ (L++D) = girth ρ L * girth ρ D := by
  induction L with
  | nil => rw [List.nil_append,girth_nil,one_mul]
  | cons I L ih => rw [List.cons_append,girth_cons,girth_cons,ih,mul_assoc]

lemma girth_single (I : Finset (Fin n)) : girth ρ [I] = size ρ I := by
  rw [girth_cons,girth_nil,mul_one]

lemma stack_zero (M : ℕ) (X : Finset ℕ) : stack M X {0} = X := by
  ext t; simp [stack_mem]

lemma insertPanels_split (L : Layout n) (S : Finset ℕ) :
    insertPanels ρ P S L = stack (girth ρ L) (insertPanels ρ P {0} L) S := by
  induction L with
  | nil =>
    rw [insertPanels,insertPanels,girth_nil]
    ext t; simp [stack_mem]
  | cons I L ih =>
    rw [insertPanels,insertPanels,girth_cons,stack_assoc,ih]

end Erdos749.Reef
