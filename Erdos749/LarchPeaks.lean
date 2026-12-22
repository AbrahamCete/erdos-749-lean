import Erdos749.LarchBook

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Larch
open Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Restore ordinary integer targets, including sums between different
clusters. Only the larger of the two scale indices is localized. -/

variable {F : Calendar} {I : Set ℕ} {V : ℕ → ℕ} {A : Set ℕ}

def Full (A : Set ℕ) (n : ℕ) := ∀ t ∈ Fjord.shell (n+2), t ∈ A+A

lemma Book.fills (h : Book C J d I V F) (hn : n ∈ I) : Full (shore F I) n := by
  intro t ht
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  rw [pow_add,mul_comm (4^n)] at hl
  rw [add_assoc,pow_add,mul_comm (4^n)] at hu
  obtain ⟨x,hx,y,hy,he⟩ := (h.valid n).fill (t:=t) (by omega) (by omega)
  exact Set.mem_add.mpr ⟨x,⟨n,hn,hx⟩,y,⟨n,hn,hy⟩,he⟩

lemma Book.lift (h : Book C J d I V F) (hn : n ∈ I) (t : ℕ) :
    ways (lifted n (F n)) (past F (slots I n)) t ≤ 64*(J^(d+1+1)*V n) := by
  let Y := past F (slots I n)
  let W (i : ℕ) := (solutions (F n) Y (t-(i+1)*4^n)).image
    fun z => (z.1+(i+1)*4^n,z.2)
  rw [← card_range 64]
  refine by_bound _ _ _ W ?_ ?_
  · rintro ⟨x,y⟩ hz
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hz
    change x ∈ _ at hx
    change x+y=t at he
    obtain ⟨i,hi,x,hx',rfl⟩ := mem_lifted.mp hx
    exact ⟨i,mem_range.mpr hi,mem_image.mpr ⟨(x,y),mem_solutions.mpr
      ⟨⟨hx',hy⟩,by dsimp only; omega⟩,rfl⟩⟩
  intro i _
  exact card_image_le.trans ((ways_biUnion ..).trans (h.charge _ hn (t-(i+1)*4^n)))

lemma Book.point (h : Book C J d I V F) (hv : Monotone V) (t : ℕ) :
    sumRep (shore F I) t ≤ 512*(J^(d+1+1)*V (Nat.log 4 t)) := by
  let U (i : ℕ) := solutions (lifted i (F i)) (past F (slots I i)) t
  let W (i : ℕ) := U i ∪ (U i).image Prod.swap
  have aux {x y i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hij : j ≤ i)
      (hx : x ∈ lifted i (F i)) (hy : y ∈ lifted j (F j)) (he : x+y=t) :
      i ∈ nearby I (Nat.log 4 t) ∧ (x,y) ∈ U i := by
    obtain ⟨hl,hu⟩ := (h.valid i).span hx
    have hu' := ((h.valid j).span hy).2.trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 4) hij))
    exact ⟨mem_filter.mpr ⟨window (by omega) (by omega),hi⟩,
      mem_solutions.mpr ⟨⟨hx,mem_biUnion.mpr ⟨j,mem_slots.mpr ⟨hij,hj⟩,hy⟩⟩,he⟩⟩
  rw [sumRep_eq]
  have hw (i : ℕ) (hi : i ∈ nearby I (Nat.log 4 t)) :
      (W i).card ≤ 128*(J^(d+1+1)*V (Nat.log 4 t)) := by
    obtain ⟨hl,hi⟩ := mem_filter.mp hi
    have hu : (U i).card ≤ 64*(J^(d+1+1)*V (Nat.log 4 t)) :=
      (h.lift hi t).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hv (mem_Icc.mp hl).2)))
    exact (card_union_le ..).trans ((Nat.add_le_add hu (card_image_le.trans hu)).trans (by omega))
  refine le_trans (by_bound _ (nearby I (Nat.log 4 t)) _ W ?_ hw) ?_
  · rintro ⟨x,y⟩ hz
    obtain ⟨he,⟨i,hi,hx⟩,⟨j,hj,hy⟩⟩ := mem_filter.mp hz
    have he : x+y=t := mem_antidiagonal.mp he
    rcases le_total j i with hij|hij
    · obtain ⟨hm,hz⟩ := aux hi hj hij hx hy he
      exact ⟨i,hm,mem_union_left _ hz⟩
    obtain ⟨hm,hz⟩ := aux hj hi hij hy hx ((add_comm ..).trans he)
    exact ⟨j,hm,mem_union_right _ (mem_image.mpr ⟨_,hz,rfl⟩)⟩
  exact (Nat.mul_le_mul_right _ (nearby_size ..)).trans (by omega)

lemma Full.volume (h : Full A n) (hu : 4^(n+3) ≤ N) :
    2^(n+2) ≤ (box A N).card := shell_volume hu h

end Erdos749.Larch
