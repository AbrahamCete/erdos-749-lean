import Erdos749.CubeBalance

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {I : Type} [Fintype I] {P : I → Finset ℕ}

/-!
Columns are prime choices; each column has a four-bit membership
pattern in the proposed additive collision. Cancel common columns and
freeze all but one group of equal patterns.
-/

abbrev Choice (P : I → Finset ℕ) := (i : I) → ↥(P i)

structure Pools (P : I → Finset ℕ) : Prop where
  prime : ∀ i, ∀ q ∈ P i, Nat.Prime q
  separate : ∀ i j q, q ∈ P i → q ∈ P j → i = j

def mult (x : Choice P) (G : Finset I) := ∏ i ∈ G, (x i).val

def row (f : I → Pattern) (j : Fin 4) := univ.filter (fun i => j ∈ f i)

def entry (x : Choice P) (f : I → Pattern) (j : Fin 4) := mult x (row f j)

def Bad (x : Choice P) (f : I → Pattern) :=
  entry x f 0 + entry x f 1 = entry x f 2 + entry x f 3 ∧
  entry x f 0 ≠ entry x f 2 ∧ entry x f 0 ≠ entry x f 3

def reduced (f : I → Pattern) := fun i => if f i = univ then (∅ : Pattern) else f i

def block (f : I → Pattern) (g : Pattern) := univ.filter (fun i => f i = g)

variable {x y : Choice P} {G : Finset I} {f : I → Pattern} {g : Pattern}

omit [Fintype I] in
lemma mult_pos (hp : Pools P) (x : Choice P) (G : Finset I) : 0 < mult x G :=
  prod_pos fun i _ => (hp.prime i _ (x i).property).pos

omit [Fintype I] in
lemma mult_identity (hp : Pools P) (h : mult x G = mult y G) (i : I) (hi : i ∈ G) :
    x i = y i := by
  have hx := hp.prime i _ (x i).property
  have hd : (x i).val ∣ mult y G := h ▸ (dvd_prod_of_mem (fun j => (x j).val) hi)
  obtain ⟨j,_,hj⟩ := ((Nat.prime_iff.mp hx).dvd_finsetProd_iff _).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hx (hp.prime j _ (y j).property)).mp hj
  have hij := hp.separate i j (x i).val (x i).property (by rw [he]; exact (y j).property)
  subst j
  exact Subtype.ext he

lemma reduced_row (x : Choice P) (f : I → Pattern) (j : Fin 4) :
    entry x (reduced f) j * mult x (block f univ) = entry x f j := by
  have hs : block f univ ⊆ row f j := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hi).2]; simp⟩
  have he : row (reduced f) j = row f j \ block f univ := by
    ext i
    simp only [row,block,mem_filter,mem_univ,true_and]
    by_cases h : f i = univ <;> simp [reduced,h]
  rw [entry,entry,he]
  exact prod_sdiff hs

lemma bad_reduced (hp : Pools P) (h : Bad x f) : Bad x (reduced f) := by
  have hh := mult_pos hp x (block f univ)
  refine ⟨Nat.eq_of_mul_eq_mul_right hh ?_,?_,?_⟩
  · rw [add_mul,add_mul,reduced_row,reduced_row,reduced_row,reduced_row]
    exact h.1
  · intro he
    exact h.2.1 (by rw [← reduced_row,← reduced_row x f 2,he])
  · intro he
    exact h.2.2 (by rw [← reduced_row,← reduced_row x f 3,he])

omit [Fintype I] in
lemma reduced_proper (f : I → Pattern) (i : I) : reduced f i ≠ univ := by
  unfold reduced
  split
  · decide
  · assumption

lemma change_row (hp : Pools P) (h : ∀ i ∉ block f g, x i = y i) (j : Fin 4) :
    change g j ((mult x (block f g):ℚ)/mult y (block f g)) (entry y f j) = entry x f j := by
  have he (H : Finset I) (hH : ∀ i ∈ H, i ∉ block f g) : mult x H = mult y H :=
    prod_congr rfl fun i hi => by rw [h i (hH i hi)]
  by_cases hj : j ∈ g
  · have hs : block f g ⊆ row f j := fun i hi =>
      mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hi).2]; exact hj⟩
    have hu (z : Choice P) : entry z f j =
        mult z (row f j \ block f g)*mult z (block f g) := (prod_sdiff hs).symm
    simp only [change,hj,ite_true]
    rw [hu,hu,he (row f j \ block f g) (fun _ hi => (mem_sdiff.mp hi).2)]
    have hy := mult_pos hp y (block f g)
    push_cast
    field_simp
  · simp only [change,hj,ite_false]
    rw [entry,entry,he]
    intro i hi hu
    exact hj ((mem_filter.mp hu).2 ▸ (mem_filter.mp hi).2)

end Erdos749.Cube
