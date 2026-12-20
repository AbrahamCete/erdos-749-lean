import Erdos749.SpliceProbe

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

variable {D : Lane n} {P : Packet D k} {S : Bands D} {α : Tags k}
variable {Ω Γ I : Type} [Fintype Ω] {b₀ u₀ : ℝ} {f : Ω → Finset (Word D.width)}
variable {B : ℝ} {L : ℕ} {W : Finset (Word D.width)}

lemma shift_count {G α : Type} [AddCommGroup G] [Fintype G] (s : Finset α)
    (V : Finset G) (f : α → G) (T : G → Finset α)
    (h : ∀ i ∈ s, ∀ v ∈ V, i ∈ T (f i+v)) (ht : ∀ t, (T t).card ≤ p) :
    s.card*V.card ≤ Fintype.card G*p := by
  rw [← card_product, ← card_univ]
  apply count_rows _ (fun i => f i.1+i.2) univ (fun _ _ => mem_univ _)
  intro t _
  apply le_trans _ (ht t)
  apply card_le_card_of_injOn Prod.fst
  · intro y hy
    obtain ⟨hu,he⟩ := mem_cell.mp hy
    obtain ⟨ha,hb⟩ := mem_product.mp hu
    exact he ▸ h y.1 ha y.2 hb
  · intro x hx y hy he
    have hh := (mem_cell.mp hx).2.trans (mem_cell.mp hy).2.symm
    rw [he] at hh
    exact Prod.ext he (add_left_cancel hh)

lemma sample_exists (m r : ℕ) : ∃ t : Finset (Word m), t.card = 2^(m+min m r) := by
  have hh : 2^(m+min m r) ≤ (univ : Finset (Word m)).card := by
    rw [card_univ, word_card, show 4 = 2^2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨t,_,ht⟩ := exists_subset_card_eq hh
  exact ⟨t,ht⟩

def sample (m r : ℕ) := (sample_exists m r).choose

lemma sample_size (h : r ≤ m) : (sample m r).card = 2^(m+r) := by
  rw [sample, (sample_exists m r).choose_spec, min_eq_right h]

def broad (D : Lane n) (b : ℕ) (Y : Finset (Word (b-D.b))) :=
  D.cage b (sample D.a D.bump) Y (sample (n-b) 0)

def region (P : Packet D k) (b : ℕ) (Y : Finset (Word (b-D.b))) (y : Word (b-D.b)) :=
  P.tickets.filter fun w => y-D.mid b w.2 ∈ Y

variable {A : Finset (Finset (Word D.width))} {Y : Finset (Word (b-D.b))}

lemma broad_size (ha : D.b ≤ b) (hb : b ≤ n) (hy : Y.card ≤ 2^(b-D.b)) :
    (broad D b Y).card ≤ 2^(D.width+D.bump) := by
  rw [broad,D.cage_size ha hb,sample_size (by unfold Lane.bump; omega),
    sample_size (Nat.zero_le _)]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hy)).trans ?_
  rw [← pow_add, ← pow_add]
  exact le_of_eq (congrArg (fun x : ℕ => 2^x) (by unfold Lane.width; omega))


lemma mass (ha : D.b ≤ b) (hb : b ≤ n) (hr : Regular P A L) (hk : 0 < k)
    (hw : broad D b Y ∈ A) (y : Word (b-D.b)) :
    (region P b Y y).card ≤ 4*L*k*2^(D.a+(n-b)) := by
  let X := sample D.a D.bump
  let Z := sample (n-b) 0
  let f (z : Tags k × Word D.width) := (D.low z.2,D.endAt b z.2)
  let T (t : Word D.a × Word (n-b)) := tests P b X Y Z t.1 y t.2
  have hh : (region P b Y y).card * (X ×ˢ Z).card ≤
      Fintype.card (Word D.a × Word (n-b))*(4*(L*k*2^D.bump)) := by
    refine shift_count _ _ f T ?_ ?_
    · intro w hw' t ht
      obtain ⟨hl,hu⟩ := mem_product.mp ht
      obtain ⟨hp,hq⟩ := mem_filter.mp hw'
      refine mem_filter.mpr ⟨hp,?_,hq,?_⟩
      · simpa only [Prod.fst_add, f, add_sub_cancel_left] using hl
      · simpa only [Prod.snd_add, f, add_sub_cancel_left] using hu
    intro t
    refine (test_bound ha hb hr hw t.1 y t.2).trans (Nat.mul_le_mul_left _ ?_)
    unfold quota
    split
    · rw [mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact le_rfl
  unfold X Z at hh
  rw [card_product,sample_size (by unfold Lane.bump; omega), sample_size (Nat.zero_le _),
    add_zero, Fintype.card_prod, word_card, word_card] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^(D.a+D.bump)*2^(n-b))
  apply hh.trans
  rw [show 4^D.a = (2^D.a)^2 by rw [← pow_mul, mul_comm, pow_mul]; rfl,
    show 4^(n-b) = (2^(n-b))^2 by rw [← pow_mul, mul_comm, pow_mul]; rfl,
    pow_add, pow_add]
  exact le_of_eq (by ring)

end Erdos749.Splice
