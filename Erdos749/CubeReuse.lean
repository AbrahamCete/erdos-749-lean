import Erdos749.CubeGeometry

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {x : ℕ → ℕ} {a b n i j : ℕ}

/-!
A genuine prefix example. With just three integer dilations per dyadic
step, including the identity, the representation function can stay
Sidon while the counting function outgrows every power of the logarithm.
-/

open Projection Erdos749.Affine

lemma Sidon.cap {A : Set ℕ} (h : Sidon A) (n : ℕ) : sumRep A n ≤ 2 := by
  rw [sumRep_eq]
  by_cases hh : (fibers A n).Nonempty
  · obtain ⟨⟨a,b⟩,hp⟩ := hh
    obtain ⟨he,ha,hb⟩ := mem_fibers.mp hp
    have hu : fibers A n ⊆ {(a,b),(b,a)} := by
      rintro ⟨c,d⟩ hq
      obtain ⟨he',hc,hd⟩ := mem_fibers.mp hq
      dsimp only at he he' ha hb hc hd
      simp only [mem_insert,mem_singleton,Prod.mk.injEq]
      rcases h c hc d hd a ha b hb (he'.trans he.symm) with h|h <;> omega
    exact (card_le_card hu).trans ((card_insert_le _ _).trans (by simp))
  · simp [not_nonempty_iff_eq_empty.mp hh]

lemma previous_layer (hx : Series x) (hj : 0 < j) (ha : a ∈ layer x i)
    (hl : 2^j ≤ a) (hu : a < 2^(j+1)) :
    ∃ n : ℕ, i = n+1 ∧ layer x n ⊆ levels (cascade x) 2 j := by
  cases i with
  | zero =>
    simp [layer] at ha
    have := Nat.one_lt_pow hj.ne' (by decide : 1 < 2)
    omega
  | succ n =>
    refine ⟨n,rfl,?_⟩
    intro b hb
    refine mem_box.mpr ⟨?_,n,hb⟩
    rw [pow_succ] at hu
    have h₁ := separated hx (show n < n+1 by omega)
    have h₂ := (layer_bounds ha).1
    have h₃ := (layer_bounds hb).2
    omega

lemma cascade_step (hx : Series x) (hj : 0 < j) :
    ∃ U : Finset ℕ, U.card ≤ 3 ∧ levels (cascade x) 2 (j+1) ⊆ U * levels (cascade x) 2 j := by
  let Z := levels (cascade x) 2
  have he (U : Finset ℕ) (hu : 1 ∈ U) (a : ℕ) (ha : a ∈ Z (j+1)) (h : a < 2^j) :
      a ∈ U * Z j :=
    Finset.mem_mul.mpr ⟨1,hu,a,mem_box.mpr ⟨h,(mem_box.mp ha).2⟩,one_mul _⟩
  by_cases hn : ∃ a ∈ Z (j+1), 2^j ≤ a
  · obtain ⟨a,ha,hl⟩ := hn
    obtain ⟨hu,i,hi⟩ := mem_box.mp ha
    obtain ⟨n,rfl,hp⟩ := previous_layer hx hj hi hl hu
    let U : Finset ℕ := {1,x (2*n),x (2*n+1)}
    refine ⟨U,?_,?_⟩
    · exact (card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    intro b hb
    by_cases h : b < 2^j
    · exact he U (by simp [U]) b hb h
    obtain ⟨hb',m,hm⟩ := mem_box.mp hb
    rw [pow_succ] at hb' hu
    have hm' := same_layer hx hm hi (by omega) (by omega)
    rw [hm'] at hm
    obtain ⟨c,hc,hc'⟩ := in_next.mp hm
    rcases hc' with h|h
    · exact Finset.mem_mul.mpr ⟨_,by simp [U],c,hp hc,h⟩
    · exact Finset.mem_mul.mpr ⟨_,by simp [U],c,hp hc,h⟩
  · refine ⟨{1},by simp,?_⟩
    intro b hb
    exact he _ (by simp) _ hb (lt_of_not_ge (fun h => hn ⟨b,hb,h⟩))

lemma no_innovation {A : Set ℕ} {U : Finset ℕ} (hu : U.card ≤ 3)
    (h : levels A 2 (j+1) ⊆ U * levels A 2 j) :
    innovation (levels A 2) 3 (j+1) = 0 := by
  let f : ℕ → RealLine := fun m => (m,0)
  have he : misses (levels A 2 (j+1)) (levels A 2 j) (U.image f) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro a ha
    obtain ⟨ha',hn⟩ := mem_filter.mp ha
    obtain ⟨m,hm,b,hb,rfl⟩ := Finset.mem_mul.mp (h ha')
    exact hn ⟨_,mem_image_of_mem _ hm,b,hb,by simp [onLine,f]⟩
  apply Nat.eq_zero_of_le_zero
  exact (innovation_le (D := U.image f) (card_image_le.trans hu)).trans (by rw [he]; simp)

theorem cascade_size (hx : Series x) (n : ℕ) :
    2^n ≤ (box (cascade x) ((n+4096)^(64*n)+1)).card := by
  rw [← layer_size hx n]
  apply card_le_card
  intro a ha
  exact mem_box.mpr ⟨Nat.lt_succ_of_le ((layer_bounds ha).2.trans (layer_height hx n)),n,ha⟩

theorem affine_cascade :
    ∃ A : Set ℕ, (∀ n, sumRep A n ≤ 2) ∧
      (∀ j : ℕ, 0 < j → ∃ U : Finset ℕ, U.card ≤ 3 ∧ levels A 2 (j+1) ⊆ U * levels A 2 j) ∧
      (∀ j : ℕ, 0 < j → innovation (levels A 2) 3 (j+1) = 0) ∧
      (∀ n : ℕ, 2^n ≤ (box A ((n+4096)^(64*n)+1)).card) := by
  obtain ⟨x,hx⟩ := prime_series
  refine ⟨cascade x,(cascade_sidon hx).cap,fun _ hj => cascade_step hx hj,?_,cascade_size hx⟩
  intro j hj
  obtain ⟨_,hu,hh⟩ := cascade_step hx hj
  exact no_innovation hu hh

end Erdos749.Cube
