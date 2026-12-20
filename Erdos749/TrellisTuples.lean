import Erdos749.TrellisChance

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
open Submodule Module Function
variable {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k : ℕ}

variable [Fintype V] {s : Finset V}

def tuples (K : Type) [Field K] [Module K V] (s : Finset V) (k : ℕ) :
    Finset (Fin k → V) :=
  univ.filter fun f => (∀ i, f i ∈ s) ∧ LinearIndependent K f

lemma mem_tuples {x : Fin k → V} :
    x ∈ tuples K s k ↔ (∀ i, x i ∈ s) ∧ LinearIndependent K x := by simp [tuples]

lemma tuples_upper (s : Finset V) : (tuples K s k).card ≤ s.card ^ k := by
  let f (x : tuples K s k) : Fin k → s :=
    fun i => ⟨x.val i, (mem_tuples.mp x.property).1 i⟩
  have hf : Injective f := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  have := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_pi_const] using this

lemma tuples_zero : 1 ≤ (tuples K s 0).card := by
  apply card_pos.mpr
  exact ⟨fun i => Fin.elim0 i, mem_tuples.mpr ⟨fun i => Fin.elim0 i, by simp⟩⟩

lemma tuples_nonempty [FiniteDimensional K V] (hs : k ≤ finrank K (span K (s : Set V))) :
    (tuples K s k).Nonempty := by
  induction k with
  | zero => exact card_pos.mp tuples_zero
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih ((Nat.le_succ k).trans hs)
    obtain ⟨h, hx'⟩ := mem_tuples.mp hx
    have := finrank_span_eq_card hx'
    rw [Fintype.card_fin] at this
    obtain ⟨v, hv, hnot⟩ : ∃ v ∈ s, v ∉ span K (Set.range x) := by
      by_contra! hno
      have hh := Submodule.finrank_mono (span_le.mpr (show (s : Set V) ⊆
        (span K (Set.range x) : Set V) from fun _ hi => hno _ hi))
      omega
    refine ⟨Fin.cons v x, mem_tuples.mpr ⟨?_, hx'.finCons hnot⟩⟩
    simpa [Fin.forall_fin_succ] using And.intro hv h

lemma tuple_step {B : ℕ}
    (hB : ∀ x ∈ tuples K s k, B ≤ 2 * #{v ∈ s | v ∉ span K (Set.range x)}) :
    (tuples K s k).card * B ≤ 2 * (tuples K s (k+1)).card := by
  let T (x : Fin k → V) := s.filter fun v => v ∉ span K (Set.range x)
  let A := (tuples K s k).sigma T
  let f (u : (x : Fin k → V) × V) : Fin (k+1) → V := Fin.cons u.2 u.1
  have hf : Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ he
    have h : (a,x) = (b,y) := (Fin.consEquiv fun _ => V).injective he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  have hh : A.image f ⊆ tuples K s (k+1) := by
    intro u hu
    obtain ⟨⟨x,v⟩,hxv,rfl⟩ := mem_image.mp hu
    obtain ⟨hx,hv⟩ := mem_sigma.mp hxv
    obtain ⟨h, hx'⟩ := mem_tuples.mp hx
    obtain ⟨hv', hnot⟩ := mem_filter.mp hv
    refine mem_tuples.mpr ⟨?_, hx'.finCons hnot⟩
    simpa [f, Fin.forall_fin_succ] using And.intro hv' h
  have hg := card_le_card hh
  rw [card_image_of_injective _ hf, show A = (tuples K s k).sigma T from rfl, card_sigma] at hg
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hg)
  rw [Finset.mul_sum]
  simpa using sum_le_sum hB

lemma tuples_lower [Fintype K] {B : ℕ} (hB : Fintype.card K ^ k ≤ B) (hs : B ≤ s.card) :
    B ^ k ≤ 2 ^ k * (tuples K s k).card := by
  induction k with
  | zero => simpa using (tuples_zero (K := K) (s := s))
  | succ k ih =>
    have hp : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have ht : 2 * Fintype.card K ^ k ≤ B := by rw [pow_succ'] at hB; exact (Nat.mul_le_mul_right _ hp).trans hB
    have hi := ih (by omega)
    have hh : ∀ x ∈ tuples K s k, B ≤ 2 * #{v ∈ s | v ∉ span K (Set.range x)} := by
      intro x hx
      let S := span K (Set.range x)
      let T := s.filter fun v => v ∈ S
      have hc : T.card ≤ Fintype.card K ^ k := by
        let g (v : T) : S := ⟨v.val, (mem_filter.mp v.property).2⟩
        have hg : Injective g := fun _ _ he => Subtype.ext (congrArg (fun z : S => z.val) he)
        have h := Fintype.card_le_of_injective g hg
        rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := K) (V := S),
          finrank_span_eq_card (mem_tuples.mp hx).2, Fintype.card_fin] at h
        exact h
      have h := card_filter_add_card_filter_not (s := s) (fun v => v ∈ S)
      change T.card + #{v ∈ s | v ∉ span K (Set.range x)} = _ at h
      omega
    rw [pow_succ, pow_succ]
    refine (Nat.mul_le_mul_right _ hi).trans ?_
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (tuple_step hh)

end Erdos749.Trellis
