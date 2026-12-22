import Erdos749.TorrentAvalanche

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Recombine *different* hits at one offset.  Crossed pairs give genuinely
different unordered sums, including when one representation is diagonal.
The maximum number charged to any one target is the square of its cap.
-/

def upto (F : Finset ℕ) (n : ℕ) := F.filter (· ≤ n)

lemma delta_mono (h : F ⊆ G) (d : ℤ) : delta F d ≤ delta G d :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (product_subset_product h h)))

def crowd (F S : Finset ℕ) (k : ℝ) :=
  (support F).filter fun n => ∃ p ∈ solutions F F n, ∃ q ∈ solutions F F n,
    p ≠ q ∧ p ≠ q.swap ∧ (↑p.1 - ↑q.1 : ℤ) ∈ hot F S k ∧
      k/2 < delta (upto F n) (↑p.1-↑q.1)

def slices (F : Finset ℕ) (d : ℤ) := (pairs F).filter fun p => gap p = d

def ready (F : Finset ℕ) (d : ℤ) (k : ℝ) :=
  (slices F d).filter fun z => k/2 < delta (upto F (max z.1 z.2)) d

def timely (F : Finset ℕ) (d : ℤ) (k : ℝ) :=
  (ready F d k ×ˢ slices F d).filter fun z => z.1 ≠ z.2

lemma half_ready {d : ℤ} {k : ℝ} (hk : k < delta F d) :
    (slices F d).card ≤ 2 * (ready F d k).card := by
  let P := fun z : Pair => k/2 < delta (upto F (max z.1 z.2)) d
  let Q := (slices F d).filter fun z => ¬ P z
  have he : (ready F d k).card + Q.card = (slices F d).card :=
    card_filter_add_card_filter_not P
  by_cases hn : Q.Nonempty
  · obtain ⟨z,hz,hm⟩ := Q.exists_max_image (fun z => max z.1 z.2) hn
    have hu : (Q.card:ℝ) ≤ delta (upto F (max z.1 z.2)) d := by
      refine Nat.cast_le.mpr (card_le_card ?_)
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hh := hm p hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp h₁).1,
        (le_max_left _ _).trans hh⟩,mem_filter.mpr ⟨(mem_product.mp h₁).2,
          (le_max_right _ _).trans hh⟩⟩,h₂⟩
    have hl := hu.trans (le_of_not_gt (mem_filter.mp hz).2)
    change k < ((slices F d).card:ℝ) at hk
    have : 2 * Q.card ≤ (slices F d).card := by
      exact_mod_cast (show 2 * (Q.card:ℝ) ≤ ((slices F d).card:ℝ) by linarith only [hk,hl])
    omega
  · have : Q.card = 0 := by simpa [card_eq_zero] using hn
    omega

lemma many_timely {d : ℤ} {k : ℝ} (hk : k < delta F d) (hh : 1 ≤ k) :
    (slices F d).card ^ 2 ≤ 4 * (timely F d k).card := by
  let P := ready F d k ×ˢ slices F d
  let Q := P.filter fun z => ¬ z.1 ≠ z.2
  have he : (timely F d k).card + Q.card = (ready F d k).card * (slices F d).card :=
    (card_filter_add_card_filter_not _).trans (card_product _ _)
  have hq : Q.card ≤ (ready F d k).card := by
    refine card_le_card_of_injOn Prod.fst
      (fun z h => (mem_product.mp (mem_filter.mp h).1).1) ?_
    intro z hz w hw h
    exact Prod.ext h ((not_not.mp (mem_filter.mp hz).2).symm.trans
      (h.trans (not_not.mp (mem_filter.mp hw).2)))
  have ht : 2 ≤ (slices F d).card := by
    have h : (1:ℝ) < ((slices F d).card:ℝ) := hh.trans_lt hk
    exact_mod_cast h
  have h₁ := Nat.mul_le_mul_right (slices F d).card (half_ready hk)
  have h₂ := Nat.mul_le_mul_left (ready F d k).card ht
  rw [sq]
  rw [mul_assoc] at h₁
  omega

def rect (F S : Finset ℕ) (k : ℝ) :=
  (hot F S k).sigma fun d => timely F d k

def costs (F S : Finset ℕ) (k : ℝ) :=
  (crowd F S k).sigma fun n => solutions F F n ×ˢ solutions F F n

variable {k α : ℝ}

lemma rectangle_count (F S : Finset ℕ) (k : ℝ) :
    (rect F S k).card ≤ (costs F S k).card := by
  let φ : (Σ _ : ℤ, Pair × Pair) → (Σ _ : ℕ, Pair × Pair) :=
    fun z => ⟨z.2.1.1 + z.2.2.2, (z.2.1.1,z.2.2.2), (z.2.1.2,z.2.2.1)⟩
  apply card_le_card_of_injOn φ
  · rintro ⟨d,⟨a,b⟩,⟨x,y⟩⟩ hz
    obtain ⟨hd,hp⟩ := mem_sigma.mp hz
    obtain ⟨hz',hne⟩ := mem_filter.mp hp
    obtain ⟨hr,h₂⟩ := mem_product.mp hz'
    obtain ⟨h₁,hready⟩ := mem_filter.mp hr
    obtain ⟨h₁',he⟩ := mem_filter.mp h₁
    obtain ⟨h₂',hf⟩ := mem_filter.mp h₂
    obtain ⟨ha,hb⟩ := mem_product.mp h₁'
    obtain ⟨hx,hy⟩ := mem_product.mp h₂'
    dsimp only [gap] at he hf
    change (a,b) ≠ (x,y) at hne
    simp only [ne_eq,Prod.mk.injEq] at hne
    have hu : (a,y) ∈ solutions F F (a+y) := mem_solutions.mpr ⟨⟨ha,hy⟩,rfl⟩
    have hv : (b,x) ∈ solutions F F (a+y) := mem_solutions.mpr ⟨⟨hb,hx⟩,by dsimp; omega⟩
    have hd' : d ≠ 0 := (mem_filter.mp hd).2.1
    have hh : a+y ∈ crowd F S k := by
      refine mem_filter.mpr ⟨mem_support.mpr ⟨a,ha,y,hy,rfl⟩,
        (a,y),hu,(b,x),hv,?_,?_,?_,?_⟩
      · intro h
        have h₃ : a = b := congrArg Prod.fst h
        omega
      · intro h
        have h₃ : a = x := congrArg Prod.fst h
        have h₄ : y = b := congrArg Prod.snd h
        omega
      · change (↑a - ↑b : ℤ) ∈ hot F S k
        rw [he]; exact hd
      · change k/2 < delta (upto F (a+y)) (↑a-↑b)
        rw [he]
        refine lt_of_lt_of_le hready (delta_mono (by
          intro t ht
          obtain ⟨ht,hl⟩ := mem_filter.mp ht
          dsimp only at hl
          exact mem_filter.mpr ⟨ht,by omega⟩) _)

    exact mem_sigma.mpr ⟨hh,mem_product.mpr ⟨hu,hv⟩⟩
  · rintro ⟨d,⟨a,b⟩,⟨x,y⟩⟩ hz ⟨e,⟨c,m⟩,⟨u,v⟩⟩ hw he
    have hd := (mem_filter.mp (mem_filter.mp (mem_product.mp
      (mem_filter.mp (mem_sigma.mp hz).2).1).1).1).2
    have he' := (mem_filter.mp (mem_filter.mp (mem_product.mp
      (mem_filter.mp (mem_sigma.mp hw).2).1).1).1).2
    have hh := congrArg (fun z : (Σ _ : ℕ, Pair × Pair) => z.2) he
    dsimp only [φ, gap] at hd he' hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := hh
    rw [← hd,← he']

lemma rect_mass (F S : Finset ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ hot F S k, delta F d ^ 2 ≤ 4 * (rect F S k).card := by
  rw [rect, card_sigma, Nat.cast_sum, Finset.mul_sum]
  refine sum_le_sum fun d hd => ?_
  change ((slices F d).card:ℝ)^2 ≤ _
  exact_mod_cast many_timely (mem_filter.mp hd).2.2 hk

theorem crowd_energy (hk : 1 ≤ k) (hc : BoundedRep F B) (S : Finset ℕ) :
    ∑ d ∈ hot F S k, delta F d ^ 2 ≤ 4 * B^2 * (crowd F S k).card := by
  refine (rect_mass F S hk).trans ((mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (rectangle_count F S k)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [costs, card_sigma, Nat.cast_sum,mul_comm (B^2),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun n _ => ?_
  rw [card_product,Nat.cast_mul]
  change reps F n * reps F n ≤ B^2
  rw [← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hc _) _

end Erdos749.Torrent
