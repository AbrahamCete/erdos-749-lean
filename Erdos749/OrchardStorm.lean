import Erdos749.OrchardPool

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

def address (S : Stage c) (t x : Tape p) : Tape p := S.key (t - x)

def target (T S : Stage c) (g : ℕ → ZMod p) (t z : Tape p)
    (τ : Tape p → Tape p) (x : Tape p) : Tape p :=
  S.topWord (z - (T.check g τ x + S.raw g (t - x)))

def storm (T S : Stage c) (g : ℕ → ZMod p) (t z : Tape p)
    (τ σ : Tape p → Tape p) :=
  hits (pool T S g t z τ) (address S t) (target T S g t z τ) σ

lemma address_inj (h : Far T S) (g : ℕ → ZMod p) (t z : Tape p) (τ : Tape p → Tape p) :
    Set.InjOn (address S t) (pool T S g t z τ) := by
  intro x hx y hy he
  apply word_ext (pool_subset hx) (pool_subset hy)
  intro i hi
  have hh := Stage.key_eq.mp he i (hi.trans_le h)
  simpa only [Pi.sub_apply, sub_right_inj] using hh

lemma enter (h : Far T S) (hτ : τ ∈ T.shifts p) (hσ : σ ∈ S.shifts p)
    (hx : x ∈ words p T.n) (he : T.check g τ x + S.check g σ (t - x) = z) :
    x ∈ storm T S g t z τ σ := by
  subst z
  have hv : S.check g σ (t - x) = S.raw g (t - x) + S.lift (σ (S.key (t - x))) := rfl
  have hu : T.check g τ x = T.raw g x + T.lift (τ (T.key x)) := rfl
  rw [storm, in_hits, pool_mem, source_mem]
  refine ⟨⟨⟨hx, ?_⟩, ?_⟩, ?_⟩
  · rw [Stage.key_eq]
    intro i hi
    have hi' := hi.trans_le (T.hn.le.trans h)
    simp only [hu, hv, Pi.add_apply, Stage.lift_low _ hi, Stage.lift_low _ hi', add_zero]
  · have hh : T.check g τ x + S.check g σ (t - x) -
        (T.raw g x + S.raw g (t - x)) =
        T.lift (τ (T.key x)) + S.lift (σ (S.key (t - x))) := by
      rw [hu, hv, add_add_add_comm, add_sub_cancel_left]
    rw [ticket, hh, Stage.top_add, Stage.lift_top (Stage.shift_mem hτ x)]
    have hz : T.topWord (S.lift (σ (S.key (t - x)))) = 0 := by
      apply word_ext (T.top_mem _) (by simp)
      intro i hi
      have hi' : T.h + i < S.h := (Nat.add_lt_add_left hi T.h).trans_le (T.hs.le.trans h)
      rw [Stage.topWord, clip_at _ _ hi, Stage.lift_low _ hi']; rfl
    rw [hz, add_zero]
  · have hh : T.check g τ x + S.check g σ (t - x) -
        (T.check g τ x + S.raw g (t - x)) = S.lift (σ (S.key (t - x))) := by
      rw [hv, ← add_assoc, add_sub_cancel_left]
    rw [target, hh, Stage.lift_top (Stage.shift_mem hσ _)]
    rfl

def blown (T S : Stage c) (g : ℕ → ZMod p) (t z : Tape p) (m : ℕ) :=
  ((T.shifts p) ×ˢ (S.shifts p)).filter fun pair =>
    m ≤ (storm T S g t z pair.1 pair.2).card

lemma blown_size (h : Far T S) (g : ℕ → ZMod p) (t z : Tape p) (m : ℕ) :
    (blown T S g t z m).card * p ^ (S.suffix * m) ≤
      (∑ τ ∈ T.shifts p, (pool T S g t z τ).card ^ m) * (S.shifts p).card := by
  let V (τ : Tape p → Tape p) :=
    (S.shifts p).filter fun σ => m ≤ (storm T S g t z τ σ).card
  have hh (τ) : (V τ).card * p ^ (S.suffix * m) ≤
      (pool T S g t z τ).card ^ m * (S.shifts p).card := by
    have he := tail_bound (fun x _ => S.key_mem (t - x)) (h.address_inj g t z τ)
      (target T S g t z τ) (words p S.suffix) m
    rw [words_card, ← pow_mul] at he
    exact he
  have eq : (blown T S g t z m).card = ∑ τ ∈ T.shifts p, (V τ).card := by
    simp only [blown, V, card_filter, sum_product]
  rw [eq, Finset.sum_mul, Finset.sum_mul]
  exact sum_le_sum fun τ _ => hh τ

lemma price_blow (h : Far T S) (hc : Curve c.D g) (hp : 2 < p)
    (t z : Tape p) (m : ℕ) :
    (blown T S g t z m).card * p ^ (S.half * m) ≤
      ((T.shifts p) ×ˢ (S.shifts p)).card * priceFactor c m := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < p by omega) (S.half * m))
  calc
    _ = (blown T S g t z m).card * p ^ (S.w * m) := by
      rw [mul_assoc, ← pow_add, ← add_mul, ← two_mul, S.hw]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < p by omega)
      (Nat.mul_le_mul_right m S.big))
    _ ≤ _ := h.blown_size g t z m
    _ ≤ _ := Nat.mul_le_mul_right _ (h.moment hc hp t z m)
    _ = _ := by rw [card_product]; ac_rfl

end Far

end Erdos749.Orchard
