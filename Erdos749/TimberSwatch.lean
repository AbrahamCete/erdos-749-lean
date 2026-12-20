import Erdos749.TimberParabola

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

lemma divide {G : Type} (S : Finset G) (I : Type) [Fintype I] (v : ℕ)
    (h : Fintype.card I*v ≤ S.card) :
    ∃ f : I → Finset G, (∀ i, f i ⊆ S) ∧ (∀ i, (f i).card = v) ∧
      ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
  have he : Fintype.card (I × Fin v) ≤ Fintype.card S := by
    rwa [Fintype.card_prod, Fintype.card_fin,Fintype.card_coe]
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le he
  let g (i : I) : Fin v ↪ G :=
    ⟨fun j => (e (i,j)).1,fun _ _ h => (Prod.mk.inj (e.injective (Subtype.ext h))).2⟩
  refine ⟨fun i => univ.map (g i),?_,?_,?_⟩
  · intro i x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact (e (i,j)).2
  · intro i
    rw [card_map,card_univ,Fintype.card_fin]
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨a,_,rfl⟩ := mem_map.mp hi
  obtain ⟨b,_,h⟩ := mem_map.mp hj
  exact hij (Prod.mk.inj (e.injective (Subtype.ext h.symm))).1

lemma field_size (h : 4 ≤ w) :
    ∃ S : Finset (Word w), Sidon S ∧ S.card ≤ 2^w ∧ 2^w ≤ 4*S.card := by
  obtain ⟨p,hp,ho,hr⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(w-2)) (by positivity)
  have he : 4*2^(w-2) = 2^w := by
    rw [show 4 = 2^2 by decide, ← pow_add,Nat.add_sub_of_le (by omega)]
  have hw : 4 ≤ 2^(w-2) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2 ≤ w-2)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨S,hs,hS⟩ := alphabet p w (by omega) (by omega)
  exact ⟨S,hS,by omega,by omega⟩

structure Swatch (w c : ℕ) where
  full : Finset (Word w)
  mark : Bool → ℕ → Finset (Word w)
  v : ℕ
  sidon : Sidon full
  small : full.card ≤ 2^w
  sub : ∀ i r, mark i r ⊆ full
  size : ∀ i r, r < c → (mark i r).card = v
  budget : 16*c ≤ 2^w → 2^w ≤ (16*c)*v
  apart : ∀ i j r s, r < c → s < c → i ≠ j ∨ r ≠ s →
    Disjoint (mark i r) (mark j s)

lemma swatch (w c : ℕ) (hc : 0 < c) : Nonempty (Swatch w c) := by
  by_cases h : 16*c ≤ 2^w
  · have hw : 4 ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^4 ≤ 2^w by omega)
    obtain ⟨S,hS,hu,hl⟩ := field_size hw
    let v := S.card / (2*c)
    have hv : S.card < 2*c*(v+1) := Nat.lt_mul_div_succ _ (by positivity)
    have hp : 0 < v := by
      exact Nat.div_pos (by omega) (by positivity)
    have hb : 2^w ≤ 16*c*v := by nlinarith
    obtain ⟨f,hf,he,hd⟩ := divide S (Bool × Fin c) v
      (by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin];exact Nat.mul_div_le ..)
    let g (i : Bool) (r : ℕ) := f (i,⟨r%c,Nat.mod_lt _ hc⟩)
    refine ⟨S,g,v,hS,hu,fun _ _ => hf _,fun _ _ _ => he _,fun _ => hb,?_⟩
    intro i j r s hr hs hne
    apply hd
    intro hq
    have hh := congrArg Fin.val (Prod.mk.inj hq).2
    dsimp only at hh
    rw [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] at hh
    exact hne.elim (fun h => h (Prod.mk.inj hq).1) (fun h => h hh)
  exact ⟨∅,fun _ _ => ∅,0,by simp [Sidon],by simp,fun _ _ => Subset.rfl,
    by simp,fun h' => (h h').elim,by simp⟩

end Erdos749.Timber
