import Erdos749.SprucePlan

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Fir
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Over each selected prime field it suffices to shatter *two* letters.
The same list of shifts 1,2,...,2^{k-1} realizes every field element
as soon as 2^k reaches the largest modulus. Shift a whole smooth
product, not each of its factors separately.
-/

def columns {α : Type} [Semiring α] [DecidableEq α] (S : Finset α) : ℕ → Finset α
  | 0 => {0}
  | k+1 => S + (columns S k).image (fun x => 2*x)

lemma column_mem {α : Type} [Semiring α] [DecidableEq α] {S : Finset α} {x : α} :
    x ∈ columns S (k+1) ↔ ∃ a ∈ S, ∃ b ∈ columns S k, a+2*b=x := by
  rw [columns,Finset.mem_add]
  constructor
  · rintro ⟨a,ha,c,hc,h⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    exact ⟨a,ha,b,hb,h⟩
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨a,ha,_,mem_image_of_mem _ hb,h⟩

lemma binary {S : Finset (ZMod p)} {x y : ZMod p} (hx : x ∈ S) (hy : y ∈ S)
    (hn : n < 2^k) : (2^k-1)*x + (y-x)*n ∈ columns S k := by
  induction k generalizing n with
  | zero =>
    simp at hn
    simp [columns,hn]
  | succ k ih =>
    rw [pow_succ'] at hn
    have hh := ih (Nat.div_lt_of_lt_mul hn)
    have he : (n:ZMod p) = ↑(n%2) + 2*↑(n/2) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → ZMod p) (Nat.mod_add_div n 2).symm
    rw [he,pow_succ]
    rcases (by omega : n%2=0 ∨ n%2=1) with hz|ho
    · exact column_mem.mpr ⟨_,hx,_,hh,by rw [hz,Nat.cast_zero];ring⟩
    · exact column_mem.mpr ⟨_,hy,_,hh,by rw [ho,Nat.cast_one];ring⟩

theorem full [Fact p.Prime] {S : Finset (ZMod p)} (hs : 2 ≤ S.card)
    (hp : p ≤ 2^k) : columns S k = univ := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp hs
  refine eq_univ_of_forall fun x => ?_
  let y := (x-(2^k-1)*a)/(b-a)
  have he := binary ha hb ((ZMod.val_lt y).trans_le hp)
  have h : b-a ≠ 0 := sub_ne_zero.mpr hn.symm
  rw [ZMod.natCast_zmod_val,show (b-a)*y=x-(2^k-1)*a by
    unfold y;field_simp,add_sub_cancel] at he
  exact he

variable {S T : Finset ℕ} {W : Tray}

lemma lift (h : Lands T W S) (k : ℕ) :
    Lands T (fun p => columns (W p) k) (columns S k) := by
  induction k with
  | zero =>
    intro z hz
    exact ⟨0,by simp [columns],fun p hp => by simpa [columns,eq_comm] using hz _ hp⟩
  | succ k ih =>
    intro z hz
    have he (p) (hp : p ∈ T) := column_mem.mp (hz _ hp)
    choose! x hx y hy hs using he
    obtain ⟨a,ha,ha'⟩ := h x hx
    obtain ⟨b,hb,hb'⟩ := ih y hy
    refine ⟨a+2*b,column_mem.mpr ⟨a,ha,b,hb,rfl⟩,fun p hp => ?_⟩
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ha' p hp,hb' p hp,hs p hp]

lemma cost (h : Cards S L 1 m) (hl : 2 ≤ L) (k : ℕ) :
    Cards (columns S k) L k (m+2*k) := by
  induction k with
  | zero =>
    intro n hn
    simp [columns] at hn
    subst n
    exact ⟨⟨[],by constructor <;> simp⟩,by simp⟩
  | succ k ih =>
    intro n hn
    obtain ⟨a,ha,b,hb,rfl⟩ := column_mem.mp hn
    obtain ⟨hs,he⟩ := ih b hb
    obtain ⟨hh,ht⟩ := h a ha
    rw [add_comm a]
    refine ⟨(hs.factor (Smooth.single le_rfl hl)).add hh,?_⟩
    have hu := ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right m (2*k)))
    rw [show m+2*(k+1) = m+2*k+2 by omega,pow_add]
    omega

end Erdos749.Fir
