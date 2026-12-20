import Erdos749.OrchardMoment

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

def source (T S : Stage c) (g : ℕ → ZMod p) (t z : Tape p) : Finset (Tape p) :=
  (words p T.n).filter fun x =>
    T.key (T.raw g x + S.raw g (t - x)) = T.key z

def ticket (T S : Stage c) (g : ℕ → ZMod p) (t z x : Tape p) : Tape p :=
  T.topWord (z - (T.raw g x + S.raw g (t - x)))

def pool (T S : Stage c) (g : ℕ → ZMod p) (t z : Tape p) (τ : Tape p → Tape p) :=
  hits (source T S g t z) T.key (ticket T S g t z) τ

lemma source_mem : x ∈ source T S g t z ↔ x ∈ words p T.n ∧
    T.key (T.raw g x + S.raw g (t - x)) = T.key z := mem_filter

lemma pool_mem : x ∈ pool T S g t z τ ↔ x ∈ source T S g t z ∧
    τ (T.key x) = ticket T S g t z x := in_hits

lemma pool_subset : pool T S g t z τ ⊆ words p T.n :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma source_fixed (h : W ⊆ source T S g t z) (hl : l.stop ≤ T.h) :
    Hold T S g t W l := by
  intro x hx y hy
  rw [Leaf.take_ext]
  intro i hi
  exact Stage.key_eq.mp ((source_mem.mp (h hx)).2.trans (source_mem.mp (h hy)).2.symm)
    i (hi.2.trans_le hl)

lemma pool_fixed (h : W ⊆ pool T S g t z τ) (he : Fixed W T.key)
    (hl : T.h ≤ l.a) (hl' : l.stop ≤ T.n) :
    Hold T S g t W l := by
  intro x hx y hy
  rw [Leaf.take_ext]
  intro i hi
  have hh : ticket T S g t z x = ticket T S g t z y :=
    (pool_mem.mp (h hx)).2.symm.trans
      ((congrArg τ (he x hx y hy)).trans (pool_mem.mp (h hy)).2)
  have he' : T.h ≤ i := hl.trans hi.1
  have hi' : i - T.h < T.suffix := by
    have := T.hs; have := hi.2.trans_le hl'; omega
  have eq := clip_eq.mp hh _ hi'
  rw [Nat.add_sub_of_le he', Pi.sub_apply, Pi.sub_apply] at eq
  exact sub_right_inj.mp eq

theorem short_source (h : Far T S) (hm : S.half ≤ T.n) (hc : Curve c.D g)
    (hp : 2 < p) (t z : Tape p) :
    (source T S g t z).card ≤ 2 ^ c.D * (words p T.suffix).card := by
  rw [mul_comm]
  apply count_bind (f := T.topWord) (card_le_card ?_)
  · intro W hw he
    apply h.price (t := t) hm hc hp (hw.trans (filter_subset _ _))
    intro x hx y hy i hi hne
    obtain ⟨l, hl, hh⟩ := leaves_cover hi
    have hh' : i < T.h := by
      by_contra! h'
      have hi' : i - T.h < T.suffix := by have := T.hs; omega
      have eq := clip_eq.mp (he _ hx _ hy) _ hi'
      rw [Nat.add_sub_of_le h'] at eq
      exact hne eq
    have hv := (leaves_cut hl).resolve_right (fun h => hh'.not_ge (h.trans hh.1))
    exact ⟨l, hl, hh, source_fixed hw hv⟩
  · intro x hx
    obtain ⟨x, -, rfl⟩ := mem_image.mp hx
    exact T.top_mem x

theorem small_keys (h : Far T S) (hm : S.half ≤ T.n) (hc : Curve c.D g)
    (hp : 2 < p) (t z : Tape p) :
    SmallKeys (source T S g t z) T.key (ticket T S g t z)
      (words p T.h) (words p T.suffix) (2 ^ c.D) := by
  refine ⟨fun _ _ => T.key_mem _, h.short_source hm hc hp t z, ?_⟩
  intro τ _ W hw he
  apply h.price (t := t) hm hc hp (hw.trans pool_subset)
  intro x hx y hy i hi hne
  obtain ⟨l, hl, hh⟩ := leaves_cover hi
  have hh' : T.h ≤ i := le_of_not_gt fun h' => hne (Stage.key_eq.mp (he _ hx _ hy) _ h')
  have hv := (leaves_cut hl).resolve_left ((hh'.trans_lt hh.2).not_ge)
  exact ⟨l, hl, hh, pool_fixed hw he hv (leaves_last hl)⟩

def priceFactor (c : Size) (m : ℕ) := (2 ^ c.D + 1) ^ (m * m)

theorem moment (h : Far T S) (hc : Curve c.D g)
    (hp : 2 < p) (t z : Tape p) (m : ℕ) :
    ∑ τ ∈ T.shifts p, (pool T S g t z τ).card ^ m ≤
      (T.shifts p).card * priceFactor c m * p ^ (S.half * m) := by
  rcases le_or_gt S.half T.n with hm | hm
  · have hr : (words p T.suffix).Nonempty := card_pos.mp (by rw [words_card]; positivity)
    have hh := (h.small_keys hm hc hp t z).moment hr m
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (show 0 < p by omega) (S.half * m)))
    exact le_trans (sum_le_sum (fun τ _ =>
      Nat.pow_le_pow_left (Nat.le_succ (pool T S g t z τ).card) m)) hh
  calc
    _ ≤ (T.shifts p).card * p ^ (S.half * m) := by
      rw [pow_mul]
      apply le_trans _ (le_of_eq (smul_eq_mul _ _))
      apply sum_le_card_nsmul
      intro τ _
      apply Nat.pow_le_pow_left
      exact (card_le_card pool_subset).trans (by
        rw [words_card]; exact Nat.pow_le_pow_right (by omega) hm.le)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by unfold priceFactor; positivity))

end Far

end Erdos749.Orchard
