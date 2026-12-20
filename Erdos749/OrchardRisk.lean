import Erdos749.OrchardStorm

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}
variable {τ σ : Tape p → Tape p}
variable {V : Finset (Tape p)}
variable {z : Tape p}

namespace Far

def allowance (c : Size) := 16 * c.M
def onset (c : Size) := priceFactor c (allowance c)

def blocked (T S : Stage c) (g : ℕ → ZMod p) :=
  ((words p S.n) ×ˢ (words p S.n)).biUnion fun pair =>
    blown T S g pair.1 pair.2 (allowance c)

lemma time (S : Stage c) : 4 * S.n ≤ S.half * allowance c := by
  calc
    _ ≤ _ := Nat.mul_le_mul_left 4 S.nbound.le
    _ = _ := by unfold allowance; rw [← S.hw]; ring

/-- All target pairs are paid for, retaining an exponentially small
exceptional proportion among pairs of entire shift tables. -/
theorem rare (h : Far T S) (hc : Curve c.D g) (hp : 2 < p)
    (hs : onset c ≤ S.n) :
    (blocked T S g).card * p ^ S.n ≤ ((T.shifts p) ×ˢ (S.shifts p)).card := by
  have hp0 : 0 < p := by omega
  let L := ((T.shifts p) ×ˢ (S.shifts p)).card
  let U := (words p S.n) ×ˢ (words p S.n)
  have he : (blocked T S g).card * p ^ (S.half * allowance c) ≤
      U.card * (L * priceFactor c (allowance c)) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [Finset.sum_mul]
    simpa only [smul_eq_mul] using sum_le_card_nsmul U _ _ fun z _ => h.price_blow hc hp z.1 z.2 (allowance c)
  unfold U at he
  rw [card_product, words_card] at he
  have hc' : priceFactor c (allowance c) ≤ p ^ S.n :=
    hs.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.le _))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp0 (3 * S.n))
  calc
    _ = (blocked T S g).card * p ^ (4 * S.n) := by
      rw [mul_assoc, ← pow_add, show S.n + 3 * S.n = 4 * S.n by omega]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0 (time S))
    _ ≤ _ := he
    _ ≤ _ := Nat.mul_le_mul_left (p ^ S.n * p ^ S.n) (Nat.mul_le_mul_left L hc')
    _ = _ := by rw [show 3 * S.n = S.n + S.n + S.n by omega, pow_add, pow_add]; unfold L; ac_rfl

theorem unblocked (h : Far T S) (hτ : τ ∈ T.shifts p) (hσ : σ ∈ S.shifts p)
    (he : (τ, σ) ∉ blocked T S g)
    (hw : Band T S g τ σ X Y t W) : W.card ≤ allowance c := by
  rcases W.eq_empty_or_nonempty with h' | ⟨x, hx⟩
  · simp [h']
  let z := T.check g τ x + S.check g σ (t - x)
  have ht : t ∈ words p S.n := by
    have hh := clip_words_add (show x ∈ words p S.n from
      in_words.mpr (fun i hi => hw.above hx (h.lt.le.trans hi)))
      (Stage.valid_mem.mp (hw.high x hx)).1
    rwa [add_sub_cancel] at hh
  have hz : z ∈ words p S.n := clip_words_add
    (in_words.mpr (fun i hi => in_words.mp (Stage.check_mem hτ g x) _ (h.lt.le.trans hi)))
    (Stage.check_mem hσ g (t - x))
  have hs : W ⊆ storm T S g t z τ σ := fun y hy =>
    h.enter hτ hσ (hw.word hy) (hw.fixed y hy x hx)
  by_contra! hh
  exact he (mem_biUnion.mpr ⟨(t, z), mem_product.mpr ⟨ht, hz⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨hτ, hσ⟩, hh.le.trans (card_le_card hs)⟩⟩)

end Far

end Erdos749.Orchard
