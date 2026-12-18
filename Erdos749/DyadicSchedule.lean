import Erdos749.DyadicStage

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

open Erdos749.Projection
variable {x : ℕ → ℕ} {S T : Finset ℕ} {a b i j m n : ℕ}

/-!
Normalize the odd core into each active shell by arbitrary doubling.
The menu for a dyadic step consists only of the identity, doubling,
and one new prime. There is no affine translation or error set.
-/

def path (x : ℕ → ℕ) : Set ℕ :=
  {u | ∃ n, 2^n ≤ u ∧ ∃ S ∈ stage x n, ∃ a : ℕ, 2^a*(∏ i ∈ S, x i) = u}

lemma path_sidon (hx : Supply x) : Sidon (path x) := by
  have he (u) (hu : u ∈ path x) : u ∈ family x := by
    obtain ⟨_,_,S,_,a,he⟩ := hu
    exact ⟨a,S,he⟩
  exact fun a ha b hb c hc d hd => hx.sidon _ (he a ha) _ (he b hb) _ (he c hc) _ (he d hd)

lemma path_shell (ha : a ∈ path x) (h : a < 2^(n+1)) :
    ∃ S ∈ stage x n, ∃ b : ℕ, 2^b*(∏ i ∈ S, x i) = a := by
  obtain ⟨m,hm,S,hs,b,hb⟩ := ha
  have hh : m ≤ n := by
    by_contra! hh
    exact h.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans hm)
  exact ⟨S,stage_mono hh hs,b,hb⟩

lemma from_old (hs : S ∈ stage x n) (hl : 2^(n+1) ≤ a) (hu : a < 2^(n+1+1))
    (ha : 2^b*(∏ i ∈ S, x i) = a) :
    ∃ u ∈ levels (path x) 2 (n+1), 2*u = a := by
  cases b with
  | zero =>
    simp only [pow_zero,one_mul] at ha
    have := (ha ▸ stage_height hs : a ≤ 2^n)
    exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)).not_ge
      (hl.trans this)).elim
  | succ b =>
    let u := 2^b*(∏ i ∈ S, x i)
    have he : 2*u = a := by rw [← ha,pow_succ',mul_assoc]
    have hn : 2^n ≤ u := by rw [pow_succ] at hl; omega
    refine ⟨u,mem_box.mpr ⟨?_,n,hn,S,hs,b,rfl⟩,he⟩
    rw [pow_succ _ (n+1)] at hu
    omega

lemma from_new (hx : Supply x) (hs : S ∈ stage x (n+1)) (hi : n ∈ S)
    (hl : 2^(n+1) ≤ a) (hu : a < 2^(n+1+1)) (ha : 2^b*(∏ i ∈ S, x i) = a) :
    ∃ u ∈ levels (path x) 2 (n+1), x n*u = a := by
  obtain ⟨m,hm,hp,hs'⟩ := recent hs hi
  let u := 2^b*(∏ i ∈ S.erase n, x i)
  have he : x n*u = a := by rw [← ha,← mul_prod_erase _ _ hi,mul_left_comm]
  have hn : 2^m ≤ u := Nat.le_of_mul_le_mul_left
    (by rw [he,mul_comm]; exact hp.trans hl) (hx.prime n).pos
  refine ⟨u,mem_box.mpr ⟨?_,m,hn,S.erase n,hs',b,rfl⟩,he⟩
  have ht := Nat.mul_le_mul_right u (hx.large n).le
  rw [pow_succ _ (n+1)] at hu
  omega

theorem path_step (hx : Supply x) (n : ℕ) :
    levels (path x) 2 (n+1+1) ⊆ ({1,2,x n} : Finset ℕ) * levels (path x) 2 (n+1) := by
  intro a ha
  obtain ⟨hu,hp⟩ := mem_box.mp ha
  by_cases hl : a < 2^(n+1)
  · exact Finset.mem_mul.mpr ⟨1,by simp,a,mem_box.mpr ⟨hl,hp⟩,one_mul _⟩
  obtain ⟨S,hs,b,hb⟩ := path_shell hp hu
  by_cases he : n ∈ S
  · obtain ⟨u,h₁,h₂⟩ := from_new hx hs he (le_of_not_gt hl) hu hb
    exact Finset.mem_mul.mpr ⟨x n,by simp,u,h₁,h₂⟩
  · obtain ⟨u,h₁,h₂⟩ := from_old (older hs he) (le_of_not_gt hl) hu hb
    exact Finset.mem_mul.mpr ⟨2,by simp,u,h₁,h₂⟩

end Erdos749.Dyadic
