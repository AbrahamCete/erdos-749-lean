import Erdos749.FlagSlice

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! Distinct levels give a unique match. At equal levels the two
complementing marks have a fixed sum with no high carry. -/

lemma single (f : Slice V T q r) (g : Slice V U q t)
    (hr : 0 < r) (hd : r*q ∣ t) (n : ℕ) : ways T U n ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨⟨ha,hb⟩,he⟩ := mem_solutions.mp hx
  obtain ⟨⟨hc,hd'⟩,he'⟩ := mem_solutions.mp hy
  have hh := Nat.ModEq.of_dvd hd ((g.lower hb).trans (g.lower hd').symm)
  have hu : x.1+x.2 ≡ y.1+y.2 [MOD r*q] := by rw [he,he']
  have ht := f.unique hr ha hc (Nat.ModEq.add_right_cancel hh hu)
  exact Prod.ext ht (by omega)

lemma pair_sum (f : Slice V T q r) (g : Slice V U q r)
    (hv : Alphabet V q M) (hr : 0 < r)
    {x y : Pair} (hx : x ∈ solutions T U n) (hy : y ∈ solutions T U n) :
    f.mark x.1 + g.mark x.2 = f.mark y.1 + g.mark y.2 := by
  have hh (z : Pair) (hz : z ∈ solutions T U n) :
      n + r*(f.mark z.1 + g.mark z.2) ≡ f.center + g.center [MOD r*q] := by
    obtain ⟨⟨ha,hb⟩,he⟩ := mem_solutions.mp hz
    rw [← he,mul_add,add_add_add_comm]
    exact (f.congruent ha).add (g.congruent hb)
  have ht (z : Pair) (hz : z ∈ solutions T U n) :
      r*(f.mark z.1 + g.mark z.2) < r*q := by
    obtain ⟨⟨ha,hb⟩,_⟩ := mem_solutions.mp hz
    have := hv.small _ (f.mem _ ha)
    have := hv.small _ (g.mem _ hb)
    exact Nat.mul_lt_mul_of_pos_left (by omega) hr
  have hu := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _)
    ((hh x hx).trans (hh y hy).symm)
  exact Nat.eq_of_mul_eq_mul_left hr (hu.eq_of_lt_of_lt (ht x hx) (ht y hy))

lemma same (f : Slice V T q r) (g : Slice V U q r)
    (hv : Alphabet V q M) (hr : 0 < r) (n : ℕ) : ways T U n ≤ 2 := by
  by_cases hn : (solutions T U n).Nonempty
  · obtain ⟨x,hx⟩ := hn
    refine le_trans ?_ (hv.sidon (f.mark x.1 + g.mark x.2))
    refine card_le_card_of_injOn (fun z : Pair => (f.mark z.1,g.mark z.2)) ?_ ?_
    · intro z hz
      have hh := (mem_solutions.mp hz).1
      exact mem_solutions.mpr ⟨⟨f.mem _ hh.1,g.mem _ hh.2⟩,pair_sum f g hv hr hz hx⟩
    · intro y hy z hz he
      have h₁ := (mem_solutions.mp hy).1
      have h₂ := (mem_solutions.mp hz).1
      exact Prod.ext (f.inj h₁.1 h₂.1 (congrArg Prod.fst he))
        (g.inj h₁.2 h₂.2 (congrArg Prod.snd he))
  · simp [ways,not_nonempty_iff_eq_empty.mp hn]

theorem selected.mixed (ht : selected V q T) (hu : selected V q U)
    (hv : Alphabet V q M) (hq : 0 < q) (n : ℕ) : ways T U n ≤ 2 := by
  obtain ⟨i,⟨f⟩⟩ := ht
  obtain ⟨j,⟨g⟩⟩ := hu
  rcases lt_trichotomy i j with h|h|h
  · exact (single f g (by positivity) (by rw [← pow_succ]; exact Nat.pow_dvd_pow _ h) _).trans
      (by decide)
  · subst j
    exact same f g hv (by positivity) _
  · rw [ways_comm]
    exact (single g f (by positivity) (by rw [← pow_succ]; exact Nat.pow_dvd_pow _ h) _).trans
      (by decide)

end Erdos749.Trap.Flag
