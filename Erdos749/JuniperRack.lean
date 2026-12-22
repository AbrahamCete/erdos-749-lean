import Erdos749.JuniperBox

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Each prime is either deleted cheaply or supplies a uniform
d-letter alphabet, independent of all later choices of letters. -/

variable {S T E : Finset ℕ}

def tails (M : ℕ) (S : Finset ℕ) := S.image (· % M)
def rack (p M : ℕ) (S : Finset ℕ) (y : ℕ) :=
  tails p (S.filter fun a => a%M = y)
def retain (p M : ℕ) (S E : Finset ℕ) :=
  S.filter fun a => E ⊆ rack p M S (a%M)

lemma rack_mem :
    x ∈ rack p M S y ↔ ∃ a ∈ S, a % M = y ∧ a % p = x := by
  simp [rack,tails,and_assoc]

lemma rack_range (hp : 0 < p) : rack p M S y ⊆ range p := by
  intro x hx
  obtain ⟨a,_,_,rfl⟩ := rack_mem.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hp)

lemma tail_count (hp : 0 < p) (hM : 0 < M) (hc : p.Coprime M) :
    (tails (p*M) S).card ≤ ∑ y ∈ tails M S, (rack p M S y).card := by
  let f (z : ℕ) := z%M
  have hh (z) (hz : z ∈ tails (p*M) S) :
      f z ∈ tails M S ∧ z%p ∈ rack p M S (f z) ∧ z < p*M := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    unfold f
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left M p), Nat.mod_mod_of_dvd _ (dvd_mul_right p M)]
    exact ⟨mem_image_of_mem _ ha,rack_mem.mpr ⟨a,ha,rfl,rfl⟩,Nat.mod_lt _ (by positivity)⟩
  let fiber (y : ℕ) := (tails (p*M) S).filter fun z => f z = y
  have he : (tails (p*M) S).card = ∑ y ∈ tails M S, (fiber y).card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr fun z hz => (hh _ hz).1]
  rw [he]
  apply sum_le_sum
  intro y _
  apply card_le_card_of_injOn (· % p)
  · intro z hz
    obtain ⟨hl,hr⟩ := mem_filter.mp hz
    rw [← hr]
    exact (hh _ hl).2.1
  intro z hz t ht he
  obtain ⟨hl,hr⟩ := mem_filter.mp hz
  obtain ⟨hl',hr'⟩ := mem_filter.mp ht
  exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨he,hr.trans hr'.symm⟩).eq_of_lt_of_lt
    (hh _ hl).2.2 (hh _ hl').2.2

lemma tail_debit (hp : 0 < p) (hM : 0 < M) (hc : p.Coprime M) (d : ℕ) :
    (tails (p*M) S).card ≤ (tails M S).card*d +
      ∑ E ∈ (range p).powersetCard d, (tails M (retain p M S E)).card*p := by
  apply (tail_count hp hM hc).trans
  let B := (range p).powersetCard d
  let pay (y : ℕ) (E : Finset ℕ) := if y ∈ tails M (retain p M S E) then p else 0
  have step (y) (hy : y ∈ tails M S) :
      (rack p M S y).card ≤ d + ∑ E ∈ B, pay y E := by
    by_cases hw : (rack p M S y).card ≤ d
    · exact hw.trans (Nat.le_add_right ..)
    obtain ⟨E,hE⟩ := powersetCard_nonempty.mpr (le_of_not_ge hw)
    obtain ⟨he,hd⟩ := mem_powersetCard.mp hE
    have hu : E ∈ B := mem_powersetCard.mpr ⟨he.trans (rack_range hp),hd⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have hx : a%M ∈ tails M (retain p M S E) := mem_image_of_mem _ (mem_filter.mpr ⟨ha,he⟩)
    have hv := single_le_sum (f:=pay (a%M)) (fun _ _ => Nat.zero_le _) hu
    rw [show pay (a%M) E = p by simp [pay,hx]] at hv
    exact ((card_le_card (rack_range hp)).trans_eq (card_range _)).trans
      (hv.trans (Nat.le_add_left ..))
  apply (sum_le_sum step).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro E _
  simp only [pay,← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (fun _ h => (mem_filter.mp h).2))

lemma extract (hp : 0 < p) (hM : 0 < M) (hc : p.Coprime M) (hd : d ≤ p) :
    (tails (p*M) S).card ≤ 2*d*(tails M S).card ∨
    ∃ E ⊆ range p, E.card = d ∧
      (tails (p*M) S).card ≤ 2*p^(d+1)*(tails M (retain p M S E)).card := by
  obtain ⟨E,hE,hmax⟩ := exists_max_image ((range p).powersetCard d)
    (fun E => (tails M (retain p M S E)).card)
    (powersetCard_nonempty.mpr (by rw [card_range];exact hd))
  have hh := tail_debit (S:=S) hp hM hc d
  have hw := sum_le_sum (s:=(range p).powersetCard d) (fun U hu =>
    Nat.mul_le_mul_right p (hmax _ hu))
  rw [sum_const,smul_eq_mul,card_powersetCard,card_range] at hw
  have hi := hw.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow p d))
  by_cases hx : (tails (p*M) S).card ≤ 2*d*(tails M S).card
  · exact Or.inl hx
  right
  refine ⟨E,(mem_powersetCard.mp hE).1,(mem_powersetCard.mp hE).2,?_⟩
  rw [pow_succ]
  nlinarith only [hh,hi,hx]

end Erdos749.Juniper
