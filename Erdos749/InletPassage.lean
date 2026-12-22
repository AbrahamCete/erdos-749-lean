import Erdos749.InletBridge

/-! The inverse map from a missing target to a missing high sum
and one low residue is injective even after cropping the output. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R : ℕ}

lemma past (D : Production e R c) (hu : u ≤ D.length) :
    #(misses (↑D.cast) D.dawn (D.dawn*2^u)) * amp e ≤
      48*(D.dawn*2^u) := by
  induction u with
  | zero => simp [misses]
  | succ u ih =>
    rw [pow_succ,← mul_assoc, mul_comm _ 2]
    have h : misses (↑D.cast) D.dawn (2*(D.dawn*2^u)) ⊆
        misses (↑D.cast) D.dawn (D.dawn*2^u) ∪
        misses (↑D.cast) (D.dawn*2^u) (2*(D.dawn*2^u)) := by
      intro t ht
      rw [missed] at ht
      rw [mem_union,missed,missed]
      rcases lt_or_ge t (D.dawn*2^u) with h'|h'
      · exact Or.inl ⟨ht.1,h',ht.2.2⟩
      · exact Or.inr ⟨h',ht.2⟩
    refine le_trans (Nat.mul_le_mul_right _ ((card_le_card h).trans (card_union_le ..))) ?_
    rw [add_mul]
    have h₁ := ih (by omega)
    have h₂ := D.each (show u < D.length by omega)
    unfold amp at *
    omega

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}
    {F : ℕ → Finset (ZMod P)}

lemma recover (ht : 5*K ≤ t/P) (hu : 5*K ≤ u/P)
    (hl : t%P=u%P) (hh : origin K a t=origin K a u) : t=u := by
  have hr : (t:ZMod P)=↑u := (ZMod.natCast_eq_natCast_iff ..).mpr hl
  have h : head K a t = head K a u := by unfold head; rw [hr]
  have hq : t/P=u/P := by rw [origin_eq a ht,hh,h,← origin_eq a hu]
  rw [← Nat.mod_add_div t P,← Nat.mod_add_div u P,hl,hq]

lemma unload {Z : Finset ℕ} (hF : ∀ x y, Page.Covers (F x) (F y))
    (ht : 5*K ≤ t/P) (ht' : t < w)
    (hz : load X K a F ∩ range w ⊆ Z)
    (ho : origin K a t ∈ (↑X : Set ℕ) + ↑X) :
    t ∈ (↑Z : Set ℕ) + ↑Z := by
  obtain ⟨x,hx,y,hy,he⟩ := Set.mem_add.mp (delivered hF ht ho)
  exact Set.mem_add.mpr ⟨x,hz (mem_inter.mpr ⟨hx,mem_range.mpr (by omega)⟩),y,
    hz (mem_inter.mpr ⟨hy,mem_range.mpr (by omega)⟩),he⟩


lemma transport {Z : Finset ℕ} (hF : ∀ x y, Page.Covers (F x) (F y))
    (hz : load X K a F ∩ range w ⊆ Z)
    (hs : 5*K*P ≤ s) (hu : u ≤ n*P) (hw : u ≤ w) :
    #(misses (↑Z) s u) ≤ P * #(misses (↑X) K n) := by
  have far : ∀ t ∈ misses (↑Z) s u, 5*K ≤ t/P :=
    fun t ht => (Nat.le_div_iff_mul_le (pos P)).mpr (hs.trans (missed.mp ht).1)
  rw [← card_range P,← card_product]
  apply card_le_card_of_injOn (fun t => (t%P,origin K a t))
  · intro t ht
    have hh := far t ht
    have hq := origin_eq a hh
    have hg : head K a t < K := bin_lt ..
    obtain ⟨_,ht',hn⟩ := missed.mp ht
    have hq' := (Nat.div_lt_iff_lt_mul (pos P)).mpr (ht'.trans_le hu)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pos P)),
      (missed (t:=origin K a t) (n:=K) (m:=n)).mpr ⟨by omega,by omega,fun ho => hn (unload hF hh (ht'.trans_le hw) hz ho)⟩⟩
  · intro t ht v hv h
    exact recover (far _ ht) (far _ hv) (congrArg Prod.fst h) (a:=a) (congrArg Prod.snd h)

end Erdos749.Inlet
