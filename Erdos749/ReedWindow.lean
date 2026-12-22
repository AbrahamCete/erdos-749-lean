import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
A moving polynomial boundary. The leading coefficient of a product is
known, so every low remainder leaves an affine space of corrections.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

abbrev Bit := ZMod 2
abbrev Word := Polynomial Bit

/-- All binary polynomials of degree strictly below the width, including zero. -/
def box (w : ℕ) : Finset Word :=
  univ.image fun v : Fin w → Bit => ((degreeLTEquiv Bit w).symm v : Word)

@[simp] theorem mem_box {p : Word} {w : ℕ} : p ∈ box w ↔ p.degree < w := by
  constructor
  · intro hp
    obtain ⟨v, _, rfl⟩ := mem_image.mp hp
    exact mem_degreeLT.mp ((degreeLTEquiv Bit w).symm v).property
  · intro hp
    let x : degreeLT Bit w := ⟨p, mem_degreeLT.mpr hp⟩
    exact mem_image.mpr ⟨degreeLTEquiv Bit w x, mem_univ _, by simp [x]⟩

@[simp] theorem card_box (w : ℕ) : #(box w) = 2 ^ w := by
  rw [box, card_image_of_injective]
  · simp [Bit, ZMod.card]
  · intro u v h
    exact (degreeLTEquiv Bit w).symm.injective (Subtype.ext h)

@[simp] theorem zero_mem_box (w : ℕ) : 0 ∈ box w := by simp

theorem box_mono {u v : ℕ} (h : u ≤ v) : box u ⊆ box v :=
  fun _ hp => mem_box.mpr ((mem_box.mp hp).trans_le (by exact_mod_cast h))

theorem sub_mem_box {p q : Word} {w : ℕ} (hp : p ∈ box w) (hq : q ∈ box w) :
    p - q ∈ box w :=
  mem_box.mpr ((degree_sub_le p q).trans_lt (max_lt (mem_box.mp hp) (mem_box.mp hq)))

theorem sub_top {p : Word} {m : ℕ} (hp : p.IsMonicOfDegree m) :
    p - X ^ m ∈ box m := by
  have hd : p.degree = (m : WithBot ℕ) := by
    rw [degree_eq_natDegree hp.monic.ne_zero, hp.natDegree_eq]
  rw [mem_box, ← hd]
  exact degree_sub_lt_left (hd.trans (degree_X_pow m).symm) hp.monic.ne_zero
    (hp.monic.trans (monic_X_pow m).symm)

/-- Subtract the known leading monomial before taking a remainder. -/
def anchor (f : Word) (m : ℕ) (r : Word) : Word :=
  X ^ m + (r - X ^ m %ₘ f)

variable {a b d e h m s w : ℕ} {p q f r : Word}

theorem correct (hf : f.Monic) (hp : p.IsMonicOfDegree m) (hr : p %ₘ f = r) :
    ∃ c ∈ box (m - f.natDegree), p = anchor f m r + f * c := by
  refine ⟨(p - X ^ m) /ₘ f, ?_, ?_⟩
  · by_cases hz : (p - X ^ m) /ₘ f = 0
    · simp [hz]
    have hn : (p - X ^ m).natDegree < m := by
      exact (natDegree_lt_iff_degree_lt (by
        intro he
        simp [he] at hz)).mpr (mem_box.mp (sub_top hp))
    have hle : f.natDegree ≤ (p - X ^ m).natDegree := by
      by_contra! h
      exact hz ((divByMonic_eq_zero_iff hf).mpr (degree_lt_degree h))
    rw [mem_box, ← natDegree_lt_iff_degree_lt hz, natDegree_divByMonic _ hf]
    omega
  · have H := modByMonic_add_div (p - X ^ m) f
    rw [sub_modByMonic, hr] at H
    unfold anchor
    rw [add_assoc, H]
    abel

theorem recognize (hf : f.Monic) (hp : p.IsMonicOfDegree m)
    (hr : p %ₘ f = r) (ht : m ≤ f.natDegree) : p = anchor f m r := by
  obtain ⟨c, hc, he⟩ := correct hf hp hr
  rw [Nat.sub_eq_zero_of_le ht, mem_box, Nat.cast_zero] at hc
  have hz : c = 0 := by
    by_contra h
    rw [degree_eq_natDegree h] at hc
    exact (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le _))) hc
  simpa [hz] using he

/-- A high place need only separate short corrections. -/
structure Place (K : Type*) [Field K] (h : ℕ) where
  read : Word →+* K
  short : Set.InjOn read ↑(box h)

variable {K : Type*} [Field K] (H : Place K h)

/-- The direction in the high field is fixed before a target is supplied. -/
def Place.span (H : Place K h) (w : ℕ) : Finset K := (box w).image H.read

theorem Place.card_span (hw : w ≤ h) : #(H.span w) = 2 ^ w := by
  rw [span, card_image_of_injOn (H.short.mono (show (↑(box w) : Set Word) ⊆ ↑(box h) from
    box_mono hw)), card_box]

theorem reconstruct (hf : f.Monic) (hF : H.read f ≠ 0) (hw : m - f.natDegree ≤ h)
    (hp : p.IsMonicOfDegree m) (hq : q.IsMonicOfDegree m)
    (hr : p %ₘ f = q %ₘ f) (hy : H.read p = H.read q) : p = q := by
  obtain ⟨c, hc, pc⟩ := correct hf hp hr
  obtain ⟨b, hb, qb⟩ := correct hf hq rfl
  rw [qb, pc, map_add, map_add, map_mul, map_mul] at hy
  have he := H.short (box_mono hw hc) (box_mono hw hb)
    (mul_left_cancel₀ hF (add_left_cancel hy))
  exact pc.trans ((congrArg (fun z => anchor f m (q %ₘ f) + f * z) he).trans qb.symm)

end Erdos749.Reed
