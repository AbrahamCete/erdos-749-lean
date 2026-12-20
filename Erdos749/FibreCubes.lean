import Erdos749.CoinReadout

/-!
A test of degree d in the vertex indicators vanishes on alternating
(d+1)-cubes of disjoint strict-pair insertions. We allow the larger
class of all tests with this property, separately for each target n.
-/

open Finset
noncomputable section
namespace Erdos749.Moment

def ends (n : ℕ) (U : Finset ℕ) := U ∪ U.image (n - ·)

lemma slot (n i : ℕ) : i ∈ slots n ↔ i < n-i := by
  simp [slots]
  omega

lemma ends_mem (n i : ℕ) (U : Finset ℕ) (hU : U ⊆ slots n) :
    i ∈ ends n U ↔ i ∈ U ∨ (i ≤ n ∧ n-i ∈ U) := by
  simp only [ends, mem_union, mem_image]
  constructor
  · rintro (hi|⟨j,hj,rfl⟩)
    · exact Or.inl hi
    have := (slot n j).mp (hU hj)
    exact Or.inr ⟨by omega, by rwa [Nat.sub_sub_self (by omega : j ≤ n)]⟩
  · rintro (hi|⟨hl,hi⟩)
    · exact Or.inl hi
    exact Or.inr ⟨_,hi,Nat.sub_sub_self hl⟩

lemma ends_test {n i : ℕ} (hi : i ∈ slots n) {U : Finset ℕ} (h : U ⊆ slots n) :
    (i ∈ ends n U ↔ i ∈ U) ∧ (n-i ∈ ends n U ↔ i ∈ U) := by
  have ha := (slot _ _).mp hi
  have hn : n-i ∉ U := fun ht => by have := (slot _ _).mp (h ht); omega
  simp [ends_mem n _ _ h, hn, Nat.sub_sub_self (by omega : i ≤ n)]

lemma ends_sub {n : ℕ} {U F : Finset ℕ} (h : U ⊆ slots n) :
    ends n U ⊆ F ↔ U ⊆ hits n F := by
  constructor
  · intro hs i hi
    have ht := ends_test (h hi) h
    exact mem_filter.mpr ⟨h hi,hs (ht.1.mpr hi),hs (ht.2.mpr hi)⟩
  · intro hs i hi
    rcases (ends_mem _ _ _ h).mp hi with hi|⟨hl,hi⟩
    · exact (mem_filter.mp (hs hi)).2.1
    have he := (mem_filter.mp (hs hi)).2.2
    rwa [Nat.sub_sub_self hl] at he

lemma ends_range {n N : ℕ} (h : n < N) {U : Finset ℕ} (hU : U ⊆ slots n) :
    ends n U ⊆ range N := by
  intro i hi
  rw [mem_range]
  rcases (ends_mem _ _ _ hU).mp hi with hi|⟨hi,_⟩
  · have := (slot _ _).mp (hU hi)
    omega
  · omega

lemma hits_add {n : ℕ} (F : Finset ℕ) {U : Finset ℕ} (h : U ⊆ slots n) :
    hits n (F ∪ ends n U) = hits n F ∪ U := by
  ext i
  by_cases hi : i ∈ slots n
  · simp [hits, hi, (ends_test hi h).1, (ends_test hi h).2]; tauto
  · simp [hits, hi, show i ∉ U from mt (@h i) hi]

lemma hits_del {n : ℕ} (F : Finset ℕ) {U : Finset ℕ} (h : U ⊆ slots n) :
    hits n (F \ ends n U) = hits n F \ U := by
  ext i
  by_cases hi : i ∈ slots n
  · simp [hits, hi, (ends_test hi h).1, (ends_test hi h).2]; tauto
  · simp [hits, hi]

lemma toggle {n : ℕ} {F U V : Finset ℕ} (h : U ⊆ hits n F) (hv : V ⊆ U) :
    (F \ ends n U) ∪ ends n V = F \ ends n (U \ V) := by
  have hu : U ⊆ slots n := h.trans (filter_subset _ _)
  have he : ends n V ⊆ F := (ends_sub (hv.trans hu)).mpr (hv.trans h)
  have hh : ends n (U \ V) = ends n U \ ends n V := by
    ext i
    simp only [ends_mem _ _ _ (sdiff_subset.trans hu), mem_sdiff, ends_mem _ _ _ hu,
      ends_mem _ _ _ (hv.trans hu)]
    have hn (j) (hj : j ∈ U) := (slot _ _).mp (hu hj)
    have hv' (j) (hj : j ∈ V) := hn j (hv hj)
    grind
  rw [hh]
  ext i
  simp only [mem_sdiff, mem_union]
  grind

/-- Boolean monomials can equivalently be replaced by arbitrary functions
of the indicated small set of vertex bits. -/
def localScore (d : ℕ) (f : Finset ℕ → ℝ) :=
  ∃ D : Finset ℕ, D.card ≤ d ∧ ∀ F G, F ∩ D = G ∩ D → f F = f G

def Cube (n d : ℕ) (f : Finset ℕ → ℝ) :=
  ∀ (F B : Finset ℕ), B ⊆ slots n → d < B.card →
    ∑ U ∈ B.powerset, (-1:ℝ)^U.card * f (F ∪ ends n U) = 0

lemma localScore.cube {d : ℕ} {f : Finset ℕ → ℝ} (h : localScore d f) (n) :
    Cube n d f := by
  obtain ⟨D,hd,hf⟩ := h
  intro F B hb hl
  have hn : ¬B ⊆ D.image (fun i => min i (n-i)) :=
    fun ht => not_le_of_gt hl ((card_le_card ht).trans (card_image_le.trans hd))
  obtain ⟨i,hi,hx⟩ := not_subset.mp hn
  have ha := (slot _ _).mp (hb hi)
  have hiD : i ∉ D := fun he => hx (mem_image.mpr ⟨i,he,min_eq_left ha.le⟩)
  have hjD : n-i ∉ D := fun he =>
    hx (mem_image.mpr ⟨_,he,by rw [Nat.sub_sub_self (by omega : i ≤ n),min_eq_right ha.le]⟩)
  rw [← insert_erase hi, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun U hu => ?_
  have hU : i ∉ U := fun he => notMem_erase _ _ (mem_powerset.mp hu he)
  have he : f (F ∪ ends n (insert i U)) = f (F ∪ ends n U) := by
    apply hf
    ext a
    simp only [ends, image_insert, mem_union, mem_inter, mem_insert]
    grind
  rw [he,card_insert_of_notMem hU,pow_succ]
  ring

lemma Cube.sum {n d : ℕ} {ι : Type} (s : Finset ι) (f : ι → Finset ℕ → ℝ)
    (h : ∀ i ∈ s, Cube n d (f i)) : Cube n d (fun F => ∑ i ∈ s, f i F) := by
  intro F B hb hl
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i hi => h i hi F B hb hl

end Erdos749.Moment
