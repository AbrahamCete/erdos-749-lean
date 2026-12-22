import Erdos749.AshSelection

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Choose the input word against any test on coefficients and outputs.
Mean discrepancy is charged once per retained prime, not per input
column. The CRT induction never requires simultaneous rectangular
shattering of the whole alphabet.
-/

variable {S : Finset ℕ}

def word (a : Access k L) (v : Fin k → ℕ) := ∑ i, (a i).val * v i

def Mix (k L M : ℕ) (S : Finset ℕ) (δ : ℝ) : Prop :=
  ∀ [NeZero M] (f : Access k L → ZMod M → ℝ), (∀ a z, 0 ≤ f a z ∧ f a z ≤ 1) →
    ∃ v : Fin k → ℕ, (∀ i, v i ∈ S) ∧
      (𝔼 a, f a (word a v)) ≤ (𝔼 a, 𝔼 z, f a z) + δ

lemma trivial_mix (hs : S.Nonempty) : Mix k L 1 S 0 := by
  intro _ f _
  obtain ⟨v,hv⟩ := hs
  refine ⟨fun _ => v,fun _ => hv,?_⟩
  rw [add_zero]
  apply expect_le_expect
  intro a _
  exact le_expect univ_nonempty fun z _ => le_of_eq (congrArg (f a) (Subsingleton.elim _ z))

lemma combine [NeZero p] [NeZero M] (hc : p.Coprime M) (f : ZMod (p*M) → ℝ) :
    (𝔼 y, 𝔼 z, f ((ZMod.chineseRemainder hc).symm (z,y))) = 𝔼 z, f z := by
  let e := ZMod.chineseRemainder hc
  rw [expect_comm, ← expect_product univ univ (fun w => f (e.symm w)),univ_product_univ]
  exact Fintype.expect_equiv e.symm.toEquiv _ _ fun _ => rfl

lemma word_crt (hc : p.Coprime M) (a : Access k L) {v : Fin k → ℕ}
    {r : Fin k → Fin d → ℕ} (hr : ∀ i j, (r i j : ZMod M) = v i)
    (x : Fin k → Fin d) :
    (ZMod.chineseRemainder hc).symm
      (dot (fun i j => (r i j : ZMod p)) (shadow p a) x, (word a v : ZMod M)) =
      word a (fun i => r i (x i)) := by
  apply (ZMod.chineseRemainder hc).injective
  rw [RingEquiv.apply_symm_apply,map_natCast]
  change (_,_) = ((word a (fun i => r i (x i)) : ZMod p),
    (word a (fun i => r i (x i)) : ZMod M))
  simp [dot,shadow,word,hr]

theorem extend [NeZero d] [Fact p.Prime] [NeZero M] (hp : p ≤ L)
    (hn : M ∣ N) (hc : p.Coprime M) (hk : 16*L^3*2^k ≤ d^k)
    {δ : ℝ} (hm : Mix k L M (broad p N d S) δ) :
    Mix k L (p*M) S (δ + loss L) := by
  intro _ f hf
  let e := ZMod.chineseRemainder hc
  let F (a : Access k L) (y : ZMod M) := 𝔼 z, f a (e.symm (z,y))
  obtain ⟨v,hv,he⟩ := hm F (fun a y =>
    ⟨expect_nonneg fun _ _ => (hf _ _).1,expect_le univ_nonempty fun _ _ => (hf _ _).2⟩)
  have he' (a) : (𝔼 y, F a y) = 𝔼 z, f a z := combine hc _
  simp only [he'] at he
  choose r hr hi using fun i => letters hn (hv i)
  let g (a : Access k L) (z : ZMod p) := f a (e.symm (z,(word a v : ZMod M)))
  obtain ⟨x,hx⟩ := reduce hp hi hk g (fun a z => hf _ _)
  refine ⟨fun i => r i (x i),fun i => (hr _ _).1,?_⟩
  have hh (a) : g a (dot (fun i j => (r i j : ZMod p)) (shadow p a) x) =
      f a (word a (fun i => r i (x i))) :=
    congrArg (f a) (word_crt hc _ (fun i j => (hr i j).2) x)
  simp only [hh] at hx
  rw [← add_assoc]
  exact hx.trans (add_le_add_left he _)

end Erdos749.Ash
