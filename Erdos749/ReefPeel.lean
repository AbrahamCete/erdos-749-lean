import Erdos749.ReefHull

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable (ρ : Fin n → ℕ) (U : Bool → Fin n → Finset ℕ)
  (I : Finset (Fin n)) (e : Fin n → ℕ) (b : Bool)

/-- Pairs of layers are read low (false) then high (true). -/
def face (s : ℕ) : Bool := decide (s % 2 = 0)

def tower (i : Fin n) : ℕ → Finset ℕ
  | 0 => {0}
  | s+1 => stack (ρ i) (U (face s) i) (tower i s)

def yard := (Fintype.piFinset fun i => tower ρ U i (e i)).image (press ρ e)
def slice (i : Fin n) := if i ∈ I then U b i else {0}
def leg := (Fintype.piFinset (slice U I b)).image (press ρ (bump I e))

lemma press_plus (x y : Fin n → ℕ) :
    press ρ (bump I e) (fun i => x i + (if i ∈ I then ρ i else 1)*y i) =
      press ρ (bump I e) x + circumference ρ I * press ρ e y := by
  unfold press
  simp_rw [mul_add,← mul_assoc,weight_paid]
  rw [sum_add_distrib,mul_sum]
  simp_rw [mul_assoc]

lemma yard_zero : yard ρ U (fun _ => 0) = {0} := by
  ext a
  simp only [yard,mem_image,Fintype.mem_piFinset,tower,mem_singleton]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simp [press,hx]
  · rintro rfl
    exact ⟨fun _ => 0,fun _ => rfl,by simp [press]⟩

lemma leg_mem {t : ℕ} : t ∈ leg ρ U I e b ↔
    ∃ x, (∀ i, x i ∈ slice U I b i) ∧ press ρ (bump I e) x = t := by
  simp only [leg,mem_image,Fintype.mem_piFinset]

lemma yard_mem {t : ℕ} : t ∈ yard ρ U e ↔
    ∃ x, (∀ i, x i ∈ tower ρ U i (e i)) ∧ press ρ e x = t := by
  simp only [yard,mem_image,Fintype.mem_piFinset]

lemma split_one (hf : ∀ i ∈ I, face (e i) = b) (i : Fin n) (t : ℕ) :
    t ∈ tower ρ U i (bump I e i) ↔
      ∃ x ∈ slice U I b i, ∃ y ∈ tower ρ U i (e i),
        x + (if i ∈ I then ρ i else 1)*y = t := by
  by_cases hi : i ∈ I
  · simp only [bump,hi,↓reduceIte,tower,hf i hi,stack_mem,slice]
  · simp [bump,slice,hi]

/-- Every subset of the low faces peels off without any carry choices. -/
theorem peel (hf : ∀ i ∈ I, face (e i) = b) :
    yard ρ U (bump I e) = stack (circumference ρ I) (leg ρ U I e b) (yard ρ U e) := by
  ext t
  constructor
  · intro ht
    obtain ⟨p,hp,rfl⟩ := (yard_mem ..).mp ht
    choose x hx y hy he using fun i => (split_one ρ U I e b hf i _).mp (hp i)
    refine stack_mem.mpr ⟨_,(leg_mem ..).mpr ⟨x,hx,rfl⟩,
      _,(yard_mem ..).mpr ⟨y,hy,rfl⟩,?_⟩
    rw [← press_plus,funext he]
  · intro ht
    obtain ⟨a,ha,c,hc,rfl⟩ := stack_mem.mp ht
    obtain ⟨x,hx,rfl⟩ := (leg_mem ..).mp ha
    obtain ⟨y,hy,rfl⟩ := (yard_mem ..).mp hc
    exact (yard_mem ..).mpr ⟨_,fun i => (split_one ρ U I e b hf i _).mpr
      ⟨_,hx i,_,hy i,rfl⟩,press_plus ..⟩

end Erdos749.Reef
