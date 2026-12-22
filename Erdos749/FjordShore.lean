import Erdos749.FjordCalendar

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Realization by ordinary integers. An arbitrary set of shell indices
may be retained; the construction of the calendar does not depend on it. -/

open FiniteTest
open scoped Pointwise

variable {F : Calendar} {H J : ℕ} {D B : ℕ → ℕ} {I : Set ℕ}

def shore (F : Calendar) (I : Set ℕ) : Set ℕ :=
  {x | ∃ n ∈ I, x ∈ lifted n (F n)}

def realize (F : Calendar) (I : Set ℕ) := pad 16 (shore F I)

def shell (m : ℕ) := Ico (4^m) (4^(m+1))

def peak (A : Set ℕ) (m : ℕ) := (shell m).sup (sumRep A)

lemma log_shell (ht : t ≠ 0) : t ∈ shell (Nat.log 4 t) :=
  mem_Ico.mpr ⟨Nat.pow_log_le_self _ ht,Nat.lt_pow_succ_log_self (by decide) _⟩

lemma shell_index (ht : t ∈ shell m) : Nat.log 4 t = m := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  have hp := lt_of_lt_of_le (by positivity : 0 < 4^m) hl
  exact le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hp.ne' hu))
    (Nat.le_log_of_pow_le (by decide) hl)

lemma Book.hits_shell (h : Book C J D B F) (hn : n ∈ I) (ht : t ∈ shell (n+2)) :
    t ∈ realize F I + realize F I := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  rw [pow_add,mul_comm (4^n)] at hl
  rw [add_assoc,pow_add,mul_comm (4^n)] at hu
  obtain ⟨x,hx,y,hy,he⟩ := (h.tile n).fill (t:=t) (by omega) (by omega)
  exact pad_sum _ _ (Set.mem_add.mpr ⟨x,⟨n,hn,hx⟩,y,⟨n,hn,hy⟩,he⟩)

lemma Book.full (h : Book C J D B F) (t : ℕ) :
    t ∈ realize F Set.univ + realize F Set.univ := by
  rcases lt_or_ge t 16 with ht|ht
  · exact pad_full _ ht
  have hm : 2 ≤ Nat.log 4 t := Nat.le_log_of_pow_le (by decide) ht
  exact h.hits_shell (n:=Nat.log 4 t-2) (Set.mem_univ _)
    (by rw [Nat.sub_add_cancel hm]; exact log_shell (by omega))

lemma past_member (hx : x ∈ lifted i (F i)) (hi : i ≤ n) :
    x ∈ past F (range (n+1)) :=
  mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),hx⟩

lemma Book.size (h : Book C J D B F) (hN : N ≤ 4^n) (hn : n ≤ 2^m) (I : Set ℕ) :
    (box (realize F I) N).card ≤ 16 + 64*C^(D m+1)*2^n := by
  have he : box (realize F I) N ⊆ range 16 ∪ past F (range n) := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_box.mp hx
    rcases hh with ⟨i,_,hi⟩|hi
    · have h' := ((h.tile i).span hi).1.trans_lt (hx.trans_le hN)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr
        ((Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp h'),hi⟩)
    exact mem_union_left _ (mem_range.mpr hi)
  refine (card_le_card he).trans ((card_union_le ..).trans ?_)
  rw [card_range]
  exact Nat.add_le_add le_rfl (((h m).ready.weaken hn le_rfl).volume (fun _ hi => mem_range.mp hi))

lemma lifted_load (F : Calendar) (n t : ℕ) :
    ways (lifted n (F n)) (past F (range (n+1))) t ≤ 64*load F n := by
  let Y := past F (range (n+1))
  let V (i : ℕ) := solutions (F n) Y (t-(i+1)*4^n)
  let Z (i : ℕ) := (V i).image fun z => (z.1+(i+1)*4^n,z.2)
  rw [← card_range 64]
  refine by_bound _ _ _ Z ?_ ?_
  · rintro ⟨x,y⟩ hz
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hz
    change x ∈ _ at hx
    change x+y=t at he
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_lifted.mp hx
    refine ⟨i,mem_range.mpr hi,mem_image.mpr ⟨(x,y),mem_solutions.mpr
      ⟨⟨?_,hy⟩,by dsimp only; omega⟩,rfl⟩⟩
    assumption
  · intro i _
    exact card_image_le.trans ((ways_biUnion ..).trans
      (pays_load F n (fun _ => t-(i+1)*4^n)))

def nearby (I : Set ℕ) (m : ℕ) := (Icc (m-3) m).filter (· ∈ I)

lemma nearby_size (I : Set ℕ) (m : ℕ) : (nearby I m).card ≤ 4 :=
  (card_filter_le ..).trans (by rw [Nat.card_Icc]; omega)

lemma Book.shore_bound (h : Book C J D B F) (t : ℕ) (I : Set ℕ) :
    sumRep (shore F I) t ≤ ∑ i ∈ nearby I (Nat.log 4 t), 128*load F i := by
  let V (i : ℕ) := solutions (lifted i (F i)) (past F (range (i+1))) t
  let U (i : ℕ) := V i ∪ (V i).image Prod.swap
  have aux {x y i j : ℕ} (hi : i ∈ I) (hij : j ≤ i)
      (hx : x ∈ lifted i (F i)) (hy : y ∈ lifted j (F j)) (he : x+y=t) :
      i ∈ nearby I (Nat.log 4 t) ∧ (x,y) ∈ V i := by
    obtain ⟨hl,hu⟩ := (h.tile i).span hx
    have hu' := ((h.tile j).span hy).2.trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 4) hij))
    exact ⟨mem_filter.mpr ⟨window (by omega) (by omega),hi⟩,
      mem_solutions.mpr ⟨⟨hx,past_member hy hij⟩,he⟩⟩
  rw [sumRep_eq]
  refine (by_cover _ _ U ?_).trans (sum_le_sum ?_)
  · rintro ⟨x,y⟩ hz
    obtain ⟨he,⟨i,hi,hx⟩,⟨j,hj,hy⟩⟩ := mem_filter.mp hz
    have he : x+y=t := mem_antidiagonal.mp he
    rcases le_total j i with hij|hij
    · obtain ⟨hm,hz⟩ := aux hi hij hx hy he
      exact ⟨i,hm,mem_union_left _ hz⟩
    obtain ⟨hm,hz⟩ := aux hj hij hy hx ((add_comm ..).trans he)
    exact ⟨j,hm,mem_union_right _ (mem_image.mpr ⟨_,hz,rfl⟩)⟩
  · intro i _
    have hl : (V i).card ≤ 64*load F i := lifted_load ..
    refine (card_union_le ..).trans (le_trans (Nat.add_le_add hl (card_image_le.trans hl)) ?_)
    omega

lemma Book.point (h : Book C J D B F) (I : Set ℕ) (t : ℕ)
    (hc : ∀ i ≤ Nat.log 4 t, i ∈ I → load F i ≤ K) :
    sumRep (realize F I) t ≤ 512*K+32 := by
  apply (Keel.pad_bound (shore F I) 16 t).trans
  refine Nat.add_le_add ((h.shore_bound t I).trans ?_) le_rfl
  calc
    _ ≤ ∑ _ ∈ nearby I (Nat.log 4 t), 128*K := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,hI⟩ := mem_filter.mp hi
      exact Nat.mul_le_mul_left _ (hc _ (mem_Icc.mp hi).2 hI)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (nearby_size ..)).trans (by omega)

lemma Book.peak_le (h : Book C J D B F) (m : ℕ) (I : Set ℕ) :
    peak (realize F I) m ≤ (∑ i ∈ nearby I m, 128*load F i) + 32 := by
  apply Finset.sup_le
  intro t ht
  have hp := h.shore_bound t I
  rw [shell_index ht] at hp
  exact (Keel.pad_bound (shore F I) 16 t).trans (Nat.add_le_add hp le_rfl)

lemma nearby_sum (I : Set ℕ) (n : ℕ) (f : ℕ → ℕ) :
    (∑ m ∈ range n, ∑ i ∈ nearby I m, f i) ≤ 4*∑ i ∈ range n, f i := by
  calc
    _ ≤ ∑ m ∈ range n, ∑ i ∈ range n, if i ≤ m ∧ m ≤ i+3 then f i else 0 := by
      apply sum_le_sum
      intro m hm
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hi).1
      exact mem_filter.mpr ⟨mem_range.mpr (hu.trans_lt (mem_range.mp hm)),hu,by omega⟩
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro i _
      rw [← sum_filter,sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (card_le_card (t:= Icc i (i+3)) (fun _ h => mem_Icc.mpr
        (mem_filter.mp h).2)).trans (by rw [Nat.card_Icc]; omega)

lemma Book.peak_sum (h : Book C J D B F) (n : ℕ) (I : Set ℕ) :
    ∑ m ∈ range n, peak (realize F I) m ≤ 512*totalLoad F n + 32*n := by
  refine (sum_le_sum (s:=range n) (fun m _ => h.peak_le m I)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_comm n]
  refine Nat.add_le_add ((nearby_sum ..).trans ?_) le_rfl
  rw [← mul_sum,← mul_assoc]
  exact le_rfl

lemma Book.prefixes (h : Book C J D B F) (t : ℕ) (ht : t < 4^(2^m)) (I : Set ℕ) :
    sumRep (realize F I) t ≤ 512*(J^(D m+1+1)*pace m)+32 := by
  apply h.point
  intro i hi _
  refine (h m).peak _ (hi.trans_lt ?_)
  by_cases he : t = 0
  · rw [he,Nat.log_zero_right]; positivity
  exact Nat.log_lt_of_lt_pow he ht

end Erdos749.Fjord
