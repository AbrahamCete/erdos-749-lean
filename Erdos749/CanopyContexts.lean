import Erdos749.CanopyMoment

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}
variable {U : Finset (Tape p)} {B : Finset (Address p)} {V : Finset (Table p)}
variable {r₀ : Pattern p}

abbrev Context (p : ℕ) := Tape p × Tape p × Tape p

def contexts (T S : Shell c) (s p : ℕ) [Fact p.Prime] : Finset (Context p) :=
  let Z := packets p (beginAt T s) S.n
  Z ×ˢ Z ×ˢ Z

def pool (T S : Shell c) (s : ℕ) (y : Tape p) :=
  (words p T.n).filter fun x => clip 0 (anchor T S s) x = clip 0 (anchor T S s) y

def conflict (T S : Shell c) (s : ℕ) (g : ℕ → ZMod p) (B : Finset (Address p)) (m : ℕ) :=
  (contexts T S s p).biUnion fun w =>
    heavy (pool T S s w.1) (stock B) (Pass T S s g w.2.1 w.2.2) m

lemma pool_input (T S : Shell c) (s : ℕ) (y : Tape p) :
    Input T S s (pool T S s y) :=
  ⟨filter_subset _ _, fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩

lemma contexts_bound (h : Far T S s) (hp : 2 < p) :
    (contexts T S s p).card ≤ p^(42*(c.H*s)) := by
  simp only [contexts, card_product, packets_card, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by have := h.length; omega)

theorem conflict_bound (h : Far T S s) (hc : Curve c.limit g) (hp : 2 < p)
    (hT : Loaded B T) (hS : Loaded B S) (m : ℕ) :
    (conflict T S s g B m).card * (p^(s/2))^m ≤
      p^(42*(c.H*s)) * ((stock B).card * (c.tax m)^m) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (contexts_bound h hp))
  exact union_bound (fun _ _ => joint_tail h hc hp hT hS (pool_input _ _ _ _) _ _ _)

lemma crop_inj (h : Far T S s) (hu : Input T S s U) :
    Set.InjOn (crop (p := p) (beginAt T s) S.n) U := by
  intro x hx y hy he
  apply word_ext (hu.mem hx) (hu.mem hy)
  intro i hi
  rcases lt_or_ge i (anchor T S s) with ha | ha
  · exact initial_eq.mp (hu.same _ hx _ hy) i ha
  · have hh := h.localized.trans ha
    rw [← crop_eq x hh (hi.trans h.lt), he, crop_eq y hh (hi.trans h.lt)]

lemma witnesses (h : Far T S s) (hu : Input T S s U) (hy : y ∈ U)
    (ht : Fixed U (target T S g f t)) :
    U.image (crop (beginAt T s) S.n) ⊆
      (pool T S s (crop (beginAt T s) S.n y)).filter fun x =>
        Pass T S s g (crop (beginAt T s) S.n t)
          (crop (beginAt T s) S.n (sample T S s g f t y)) x f := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
  have he := hu.same x hx y hy
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨crop_words _ _ (hu.mem hx), crop_initial _ _ he⟩,
    h.crop_pass (h.sampled he (ht x hx y hy))⟩

theorem clear (h : Far T S s) (hf : f ∈ stock B) (hn : f ∉ conflict T S s g B m)
    (hu : Input T S s U) (ht : Fixed U (target T S g f t)) : U.card ≤ m := by
  rcases U.eq_empty_or_nonempty with h0 | ⟨y,hy⟩
  · simp [h0]
  by_contra! hh
  let C := crop (p := p) (beginAt T s) S.n
  let w : Context p := (C y, C t, C (sample T S s g f t y))
  have hw : w ∈ contexts T S s p :=
    mem_product.mpr ⟨crop_in _ _ _, mem_product.mpr ⟨crop_in _ _ _, crop_in _ _ _⟩⟩
  apply hn
  apply mem_biUnion.mpr
  refine ⟨w, hw, in_heavy.mpr ⟨hf, ?_⟩⟩
  have hb := card_le_card (witnesses h hu hy ht)
  rw [card_image_of_injOn (crop_inj h hu)] at hb
  exact hh.le.trans hb

end Erdos749.Canopy
