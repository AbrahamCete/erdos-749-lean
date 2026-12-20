import Erdos749.SextetBook

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

/-- A very loose budget. The hypotheses keep K independent of N. -/
structure Size (a : Coin) (N : ℕ) (σ K : ℝ) : Prop where
  pos : 0 < σ
  small : σ ≤ 1
  point : ∀ i, a.p i ≤ σ
  large : 10000000000 ≤ K
  price : 10000000000*(∑ i ∈ range N, a.p i ^ 2) ≤ K

lemma Size.one (h : Size a N σ K) : 1 ≤ K := by linarith [h.large]
lemma Size.kp (h : Size a N σ K) : 0 < K := by linarith [h.large]

def weightSum (a : Coin) (C : Finset V) := ∑ Z ∈ C, wt a Z

lemma pieces_le {α : Type} {J : Finset α} {G : α → Finset V}
    (a : Coin) (h : ∀ D ∈ C, ∃ i ∈ J, D ∈ G i) :
    weightSum a C ≤ ∑ i ∈ J, weightSum a (G i) := by
  let f (i : α) (D : V) := if D ∈ G i then wt a D else 0
  have hh : weightSum a C ≤ ∑ D ∈ C, ∑ i ∈ J, f i D := by
    refine sum_le_sum fun D hD => ?_
    obtain ⟨i, hi, he⟩ := h D hD
    have hu : ∀ i ∈ J, 0 ≤ f i D := fun _ _ => by
      unfold f; split; exact wt_pos a D; exact le_rfl
    exact (le_of_eq (ite_eq_left he).symm).trans (single_le_sum hu hi)
  rw [sum_comm] at hh
  refine hh.trans (sum_le_sum fun i _ => ?_)
  unfold f weightSum
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hz => (mem_filter.mp hz).2)
    (fun _ _ _ => wt_pos a _)

lemma split_le {E F : Finset V} (a : Coin) (h : ∀ D ∈ C, D ∈ E ∨ D ∈ F) :
    weightSum a C ≤ weightSum a E + weightSum a F := by
  let g (b : Bool) := if b then E else F
  have hh (D) (hd : D ∈ C) : ∃ b ∈ (@univ Bool _), D ∈ g b := by
    rcases h _ hd with hx | hx
    · exact ⟨true,mem_univ _,hx⟩
    · exact ⟨false,mem_univ _,hx⟩
  simpa [g,add_comm] using pieces_le a hh

lemma slice (a : Coin) (h : ∀ D ∈ C, X ⊆ D) :
    weightSum a C = wt a X * weightSum a (C.image (· \ X)) := by
  have hi : Set.InjOn (fun D : V => D \ X) C := by
    intro D hd B hb he
    rw [← union_sdiff_of_subset (h D hd), ← union_sdiff_of_subset (h B hb)]
    exact congrArg (X ∪ ·) he
  rw [weightSum,weightSum,sum_image hi, Finset.mul_sum]
  exact sum_congr rfl fun D hd => (mul_comm _ _ |>.trans (prod_sdiff (h D hd))).symm

lemma attach {α : Type} {J : Finset α} {F : α → Finset V} {E : α → V} {L : ℝ}
    (h : ∀ D ∈ C, ∃ i ∈ J, D ∈ F i)
    (he : ∀ i ∈ J, ∀ D ∈ F i, E i ⊆ D)
    (hb : ∀ i ∈ J, weightSum a ((F i).image (· \ E i)) ≤ L) :
    weightSum a C ≤ (∑ i ∈ J, wt a (E i))*L := by
  apply (pieces_le a h).trans
  rw [Finset.sum_mul]
  exact sum_le_sum fun i hi => by
    rw [slice a (he i hi)]
    exact mul_le_mul_of_nonneg_left (hb i hi) (wt_pos a _)

def choices (P : V) (N : ℕ) :=
  (range N).sigma fun i => (range N).filter fun j => j ≠ i ∧ Mutual P i j
def pair (z : Σ _ : ℕ, ℕ) : V := {z.1,z.2}

lemma choice_info {z : Σ _ : ℕ, ℕ} (h : z ∈ choices P N) :
    z.1 < N ∧ z.2 ≠ z.1 ∧ Mutual P z.1 z.2 := by
  obtain ⟨hi,hj⟩ := mem_sigma.mp h
  exact ⟨mem_range.mp hi,(mem_filter.mp hj).2⟩

lemma swap_cost (a : Coin) (P : V) (N) :
    (∑ z ∈ choices P N, a.p z.2 ^ 2) = ∑ z ∈ choices P N, a.p z.1 ^ 2 := by
  simp only [choices,sum_sigma,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : (i ≠ j ∧ Mutual P j i) ↔ (j ≠ i ∧ Mutual P i j) :=
    ⟨fun ⟨h,h₁,h₂⟩ => ⟨Ne.symm h,h₂,h₁⟩,fun ⟨h,h₁,h₂⟩ => ⟨Ne.symm h,h₂,h₁⟩⟩
  simp only [h]

lemma first_cost (a : Coin) (N) (hp : P.card ≤ 30) :
    (∑ z ∈ choices P N, a.p z.1 ^ 2) ≤ 2000000 * ∑ i ∈ range N, a.p i ^ 2 := by
  rw [choices,sum_sigma,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hc : ((range N).filter fun j => j ≠ i ∧ Mutual P i j) ⊆ book (insert i P) :=
    fun _ hj => (mem_filter.mp hj).2.2.1
  have hh := (card_le_card hc).trans (book_count ((card_insert_le _ _).trans (by omega)))
  dsimp only
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (sq_nonneg _)

lemma Size.singles (h : Size a N σ K) (hp : P.card ≤ 30) :
    (∑ i ∈ book P, wt a {i}) ≤ (K/4)*σ := by
  have he (i : ℕ) (_ : i ∈ book P) : wt a {i} ≤ σ := by simpa [wt] using h.point i
  have hh := sum_le_card_nsmul _ _ _ he
  rw [nsmul_eq_mul] at hh
  have hf : ((book P).card : ℝ) ≤ 2000000 := by exact_mod_cast book_count (P := P) (by omega)
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [h.large]) h.pos.le)

lemma Size.pairs (h : Size a N σ K) (hp : P.card ≤ 30) :
    (∑ z ∈ choices P N, wt a (pair z)) ≤ K/4 := by
  have he (z) (hz : z ∈ choices P N) :
      2 * wt a (pair z) ≤ a.p z.1 ^ 2 + a.p z.2 ^ 2 := by
    have hh := (choice_info hz).2.1
    rw [pair,wt,prod_insert (by simpa using hh.symm),prod_singleton]
    linarith [sq_nonneg (a.p z.1 - a.p z.2)]
  have hh := sum_le_sum he
  rw [← Finset.mul_sum,sum_add_distrib,swap_cost] at hh
  linarith only [h.price,h.large,hh,first_cost a N hp]

end Erdos749.Moment.Sextet
