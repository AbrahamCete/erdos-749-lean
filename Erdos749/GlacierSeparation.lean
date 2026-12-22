import Erdos749.GlacierGreedy

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Approximate dissociativity: even the sums with arbitrary digits in
{0,...,R} are W-separated. One nontrivial relation determines the final
point once the residual (in a list of 2W+1 choices) is specified.
-/

abbrev Digits (R : ℕ) := ℕ → Fin (R+1)

def value (P : Finset ℕ) (u : Digits R) := ∑ x ∈ P, (u x).val * x

def Separated (R W : ℕ) (P : Finset ℕ) :=
  ∀ u v : Digits R, value P u ≤ value P v + W → value P v ≤ value P u + W →
    ∀ x ∈ P, u x = v x

def loss (s R W : ℕ) := (R+1)^((s+1)*2) * (2*W+1)

abbrev Base (P : Finset ℕ) (R : ℕ) := (P → Fin (R+1)) × Fin (R+1)
abbrev Code (P : Finset ℕ) (R W : ℕ) := Base P R × Base P R × Fin (2*W+1)

def recorded (P : Finset ℕ) (x : ℕ) (u : Digits R) : Base P R := (fun z => u z, u x)

lemma obstruct (h : Separated R W F) (hx : ¬ Separated R W (insert x F)) :
    ∃ (u v : Digits R) (e : Fin (2*W+1)), (u x).val ≠ (v x).val ∧
      (u x).val * x + value F u + W = (v x).val * x + value F v + e.val := by
  have hn : x ∉ F := by
    intro he
    exact hx (by rwa [insert_eq_of_mem he])
  unfold Separated at hx
  push Not at hx
  obtain ⟨u,v,h₁,h₂,y,hy,huv⟩ := hx
  have hu : value (insert x F) u = (u x).val * x + value F u := sum_insert hn
  have hv : value (insert x F) v = (v x).val * x + value F v := sum_insert hn
  rw [hu,hv] at h₁ h₂
  refine ⟨u,v,⟨(u x).val * x + value F u + W - ((v x).val * x + value F v),
    by omega⟩,?_,by dsimp; omega⟩
  intro he
  rw [he] at h₁ h₂
  apply huv
  rcases mem_insert.mp hy with rfl|hy
  · exact Fin.ext he
  · exact h _ _ (by omega) (by omega) _ hy

lemma records {u v : Digits R} (h : recorded F x u = recorded F y v) :
    (u x).val = (v y).val ∧ value F u = value F v := by
  refine ⟨congrArg (fun z => z.2.val) h, sum_congr rfl fun z hz => ?_⟩
  rw [show u z = v z from congrArg (fun t => t.1 ⟨z,hz⟩) h]

lemma block_size (h : Separated R W F) (hn : F.card ≤ s) (S : Finset ℕ) :
    (S.filter fun x => ¬ Separated R W (insert x F)).card ≤ loss s R W := by
  let Q := S.filter fun x => ¬ Separated R W (insert x F)
  have he (x : Q) := obstruct h (mem_filter.mp x.property).2
  choose u v e hne heq using he
  let f : Q → Code F R W := fun x => (recorded F x (u x),recorded F x (v x),e x)
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨h₁,h₂,h₃⟩ := (show recorded F x (u x) = recorded F y (u y) ∧
        recorded F x (v x) = recorded F y (v y) ∧ e x = e y from by
      simpa only [f,Prod.mk.injEq] using he)
    obtain ⟨h₄,h₅⟩ := records h₁
    obtain ⟨h₆,h₇⟩ := records h₂
    have hh := heq x
    rw [h₄,h₅,h₆,h₇,h₃] at hh
    apply Subtype.ext
    have ht : (((u y y).val:ℤ)-(v y y).val) * ((x.val:ℤ)-y.val) = 0 := by
      have h := heq y
      zify at hh h
      linarith only [hh,h]
    have hn' : (((u y y).val:ℤ)-(v y y).val) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hne y)
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hn')
  have ht := Fintype.card_le_of_injective f hi
  simp only [Code, Base,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe] at ht
  refine ht.trans ?_
  rw [loss, pow_mul, sq, pow_succ]
  have hw := Nat.mul_le_mul_right (R+1) (Nat.pow_le_pow_right (by omega : 0 < R+1) hn)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hw hw)

theorem separated_rule (s R W : ℕ) :
    Admissible (Separated R W) s (loss s R W) :=
  ⟨by simp [Separated], fun _ h hn => block_size h hn⟩

end Erdos749.Glacier
