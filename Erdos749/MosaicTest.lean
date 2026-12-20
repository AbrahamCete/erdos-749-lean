import Erdos749.MosaicLaw
import Erdos749.MosaicPair
import Erdos749.MosaicRatio

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-!
Start with X forced and no further strict hits allowed at targets T.
Adding one target n uses the falling factorials of its *new* hits.
This separates the overlap of different target matchings exactly.
-/

variable {X Y S T F : V} {n i j R L : ℕ} {a : Coin} {δ σ : ℝ}

def State (T X F : V) := X ⊆ F ∧ stable T X F

def pin (T X : V) : M := fun F => if State T X F then 1 else 0

def test (T X : V) (n j : ℕ) : M :=
  fun F => if State T X F then fall j (count n F - count n X) else 0

def step (T X : V) (n i : ℕ) :=
  i ∉ hits n X ∧ stable T X (extend n i X)

lemma sandwich (hx : X ⊆ Y) (hy : Y ⊆ F) :
    State T X F ↔ stable T X Y ∧ State T Y F := by
  constructor
  · intro h
    have hh (n) (hn : n ∈ T) : hits n X = hits n Y :=
      eq_of_subset_of_card_le (hits_grow hx _)
        (by rw [h.2 _ hn];exact card_le_card (hits_grow hy _))
    exact ⟨hh,hy,fun n hn => (hh n hn).symm.trans (h.2 n hn)⟩
  · rintro ⟨g,_,h⟩
    exact ⟨hx.trans hy,fun n hn => (g n hn).trans (h n hn)⟩

lemma grow_event (hi : i ∈ slots n) :
    step T X n i ∧ State T (extend n i X) F ↔
      State T X F ∧ i ∈ hits n F \ hits n X := by
  constructor
  · rintro ⟨⟨h₁,h₂⟩,hg⟩
    have hx := (grow _ _ _).trans hg.1
    exact ⟨(sandwich (grow _ _ _) hg.1).2 ⟨h₂,hg⟩,
      mem_sdiff.mpr ⟨(extend_test hi hx).mp hg.1,h₁⟩⟩
  · rintro ⟨hg,hi'⟩
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi'
    have hh := (sandwich (grow _ _ _) ((extend_test hi hg.1).mpr h₁)).mp hg
    exact ⟨⟨h₂,hh.1⟩,hh.2⟩

lemma first (T X : V) (n) : test T X n 0 = pin T X := by
  ext F
  simp [test,pin,fall]

lemma inc (d j : ℕ) : fall (j+1) d = d * fall j (d-1) := by
  cases d
  · simp [fall,Nat.descFactorial_succ]
  · rw [fall,fall,Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.succ_sub_one]

lemma branch (T X : V) (n j) :
    test T X n (j+1) = ∑ i ∈ slots n, if step T X n i then test T (extend n i X) n j else 0 := by
  ext F
  let B := hits n F \ hits n X
  let w := fall j (count n F - count n X - 1)
  have he (i) (hi : i ∈ slots n) :
      (if step T X n i then test T (extend n i X) n j else (0:M)) F =
        if State T X F then (if i ∈ B then w else 0) else 0 := by
    have hh := grow_event (T := T) (X := X) (F := F) hi
    by_cases h : State T X F ∧ i ∈ B
    · obtain ⟨hg,hf⟩ := hh.mpr h
      rw [ite_eq_left hg,test,ite_eq_left hf,extend_count hi hg.1,ite_eq_left h.1,ite_eq_left h.2]
      unfold w
      rw [Nat.sub_sub]
    unfold B at h ⊢
    simp only [ite_apply,Pi.zero_apply,test]
    split_ifs <;> first | rfl | tauto
  rw [Finset.sum_apply,sum_congr rfl he,sum_ite_irrel,test]
  split
  next h =>
    have hb : B ⊆ slots n := sdiff_subset.trans (filter_subset _ _)
    have hg : (slots n).filter (· ∈ B) = B := by
      ext k
      exact mem_filter.trans ⟨And.right,fun g => ⟨hb g,g⟩⟩
    rw [← sum_filter,hg,sum_const,nsmul_eq_mul,inc]
    have hc : B.card = count n F - count n X :=
      card_sdiff_of_subset (hits_grow h.1 _)
    rw [hc]
  · simp

lemma quartic_zero {d : ℕ} (h : d ≤ 4) :
    alt (fun j => fall j d) = if d = 0 then 1 else 0 := by
  interval_cases d <;> norm_num [alt,fall,Nat.descFactorial_succ]

lemma append_eval (T X : V) (n) (hs : Safe F) :
    pin (insert n T) X F = alt (fun j => test T X n j F) := by
  have he : State (insert n T) X F ↔ State T X F ∧ hits n X = hits n F := by
    simp only [State,stable,forall_mem_insert];tauto
  rw [pin]
  by_cases h : State T X F
  · have hh := hs n
    rw [r,ordered] at hh
    have hg : count n F - count n X = 0 ↔ hits n X = hits n F := by
      rw [Nat.sub_eq_zero_iff_le]
      exact ⟨fun g => eq_of_subset_of_card_le (hits_grow h.1 n) g,
        fun g => by rw [count,count,g]⟩
    simp only [test,ite_eq_left h]
    rw [quartic_zero (by omega)]
    simp only [hg,he,h,true_and]
  simp [test,alt,h,he]


lemma read_next (ψ : M →ₗ[ℝ] ℝ) (T X n j) :
    ψ (test T X n (j+1)) =
      ∑ i ∈ slots n, if step T X n i then ψ (test T (extend n i X) n j) else 0 := by
  rw [branch,map_sum]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

lemma read_add (a : Coin) (R S T X n) :
    E a R S (pin (insert n T) X) =
      alt (fun j => E a R S (test T X n j)) := by
  let f := test T X n
  let g := f 0 - f 1 + (2:ℝ)⁻¹ • f 2 - (6:ℝ)⁻¹ • f 3 + (24:ℝ)⁻¹ • f 4
  have he (F : V) (_ : F ⊆ S) (hs : Safe F) :
      pin (insert n T) X F = g F := by
    rw [append_eval _ _ _ hs]
    simp only [g,f,alt,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [restrict a he]
  simp only [g,f,alt,map_add,map_sub,map_smul,smul_eq_mul]
  ring

lemma read_empty (a : Coin) (hx : X ⊆ S) (hc : X.card ≤ R) :
    E a R S (pin ∅ X) = wt a X * mass X := by
  have he : pin ∅ X = Marked.test X := by ext; simp [pin,State,stable,Marked.test]
  rw [he,read a hx,kernel,ite_eq_left hc]

end Erdos749.Moment.Mosaic
