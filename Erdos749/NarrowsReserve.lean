import Erdos749.NarrowsCensus

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {E Y Z : Finset ℕ} {uₙ : Mark n} {vₗ : Mark l} {V : Word n}
variable {σ : Table n} {τ : Table l}

def refusals (n l : ℕ) : Finset (Table n) :=
  (univ : Finset (Mark n × Mark l × Word n)).biUnion fun p =>
    overload (prelist p.1 p.2.1 p.2.2) (prizes l p.1 p.2.2) (purse n)

lemma refused_count (hn : Mature n) (hl : Mature l) (hd : Long l n) :
    2^(6*n)*(refusals n l).card ≤ 2^(4*n)*Fintype.card (Table n) := by
  unfold refusals
  refine le_trans (multiply_union _ _ (b:=Fintype.card (Table n)) ?_) ?_
  swap
  · apply Nat.mul_le_mul_right
    rw [card_univ,Fintype.card_prod,Fintype.card_prod (α:=Mark l) (β:=Word n),word_card]
    refine (Nat.mul_le_mul (tiny_marks hn) (Nat.mul_le_mul_right _
      ((tiny_marks hl).trans (Nat.pow_le_pow_right (by decide) hd.le)))).trans ?_
    rw [show 4=2^2 by rfl,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro p _
  exact overload_small (prelist_small hl hn hd _ _ _) (prize_cost hn hd _ _) (net_reserve hn hd)

def discard (n : ℕ) :=
  ((range n).filter fun l => Mature l ∧ Long l n).biUnion fun l => refusals n l

lemma half_discard (hn : Mature n) : 2*(discard n).card < Fintype.card (Table n) := by
  have hh : 2^(6*n)*(discard n).card ≤ n * (2^(4*n)*Fintype.card (Table n)) := by
    unfold discard
    refine (multiply_union _ _ (b:=2^(4*n)*Fintype.card (Table n)) ?_).trans
      (Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans (card_range _).le))
    intro l hl
    exact refused_count hn (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2
  have hpos : 0 < Fintype.card (Table n) :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ => 0⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(6*n))
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left 2 hh).trans_lt
  rw [← mul_assoc,←mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ hpos
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide : 0 < 2)) (by positivity))
  rw [←pow_succ',←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := hn.positive;omega)

lemma discard_lt (hn : Mature n) : (discard n).card < Fintype.card (Table n) := by
  have := half_discard hn;omega

def Fair (σ : Table n) :=
  ∀ l, Mature l → Long l n → ∀ u : Mark n, ∀ v : Mark l, ∀ V : Word n,
    (winners (prelist u v V) (prizes l u V) σ).card ≤ purse n

/-- Uniform avoidance does not exhaust the table space: impose all
thin-layer coverage tests at the same time. -/
theorem reserve_both (hn : Mature n) :
    ∃ σ : Table n, Fair σ ∧ σ ∉ Estuary.failures hn := by
  have hc : (discard n ∪ Estuary.failures hn).card < (univ : Finset (Table n)).card := by
    rw [card_univ]
    refine lt_of_le_of_lt (card_union_le ..) ?_
    have := half_discard hn
    have := Estuary.failures_small hn
    omega
  obtain ⟨σ,_,hσ⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨σ,?_,fun h => hσ (mem_union_right _ h)⟩
  intro l hl hd u v V
  apply le_of_not_gt
  intro hh
  have := hd.run_lt hn
  apply hσ
  apply mem_union_left
  unfold discard refusals overload
  exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hd⟩,
    mem_biUnion.mpr ⟨(u,v,V),mem_univ _,mem_filter.mpr ⟨mem_univ _,hh.le⟩⟩⟩

/-- A single table simultaneously suppresses all the stale geometries, for
every target, all old and new marks, and *all* old tables. -/
theorem reserve (hn : Mature n) : ∃ σ : Table n, Fair σ :=
  (reserve_both hn).imp fun _ h => h.1

lemma Fair.keys (hf : Fair σ) (hn : Mature n) (hl : Mature l) (hd : Long l n)
    (hx : ∀ y ∈ Y, Seen σ uₙ (V-y).val) (hy : ∀ y ∈ Y, Seen τ vₗ y)
    (hb : ∀ y ∈ Y, y < 4^(l+run l+1)) :
    (Y.image (fun y : ℕ => key n (V-y).val)).card ≤ purse n := by
  apply le_trans _ (hf l hl hd uₙ vₗ V)
  apply card_le_card
  intro _ hk
  obtain ⟨y,hz,rfl⟩ := mem_image.mp hk
  exact mem_filter.mpr ⟨prelist_mem
    ((hb y hz).trans_le (Nat.pow_le_pow_right (by decide) (hd.run_lt hn))) (hx y hz) (hy y hz),
    prize_mem (hx y hz) hn (hb y hz)⟩

end Erdos749.Narrows
