import Erdos749.InletSpread

/-! An arbitrary old set can be followed by an almost full power
range, with a price strictly below the first power of logarithm. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

structure Extension (e s : ℕ) (Y Z : Finset ℕ) : Prop where
  keeps : Y ⊆ Z
  delay : ∀ z ∈ Z, z ∉ Y → 2^(s-9) ≤ z
  ends : ∀ z ∈ Z, z < endAt s e
  peak : ∀ t, sumRep (↑Z) t ≤ budget e
  bright : lit (↑Z) s e

def step (e : ℕ) := ∀ s, Window e s → ∀ Y : Finset ℕ, (∀ y ∈ Y, y < before s e) →
  (∀ t, sumRep (↑Y) t ≤ budget e) → ∃ Z, Extension e s Y Z

variable {b B : ℝ} {d : ℕ}

lemma attach {W : Finset ℕ}
    (hy : ∀ y ∈ Y, y < before s e)
    (hn : ∀ t, sumRep (↑Y) t ≤ budget e)
    (h₁ : ∀ y ∈ Y, 2*y < u) (ht : 2^(s-9) ≤ u)
    (hW : ∀ z ∈ W, u ≤ z)
    (hb : ∀ Z : Finset ℕ, W ∩ range (endAt s e) ⊆ Z → lit (↑Z) s e)
    (hx : ∀ t, Costs (PairAt W W t) k)
    (hm : ∀ t < 2*endAt s e, Costs (PairAt W Y t) l)
    (hc : k+l+l ≤ budget e) :
    ∃ Z, Extension e s Y Z := by
  let Z := Y ∪ (W ∩ range (endAt s e))
  have hz : W ∩ range (endAt s e) ⊆ Z := subset_union_right
  have hw : ∀ z ∈ Z, z < endAt s e := by
    intro z h'
    rcases mem_union.mp h' with hy'|hz'
    · exact (hy z hy').trans_le (Nat.pow_le_pow_right (by decide)
        (show s-32*amp e ≤ s+span e by omega))
    · exact mem_range.mp (mem_inter.mp hz').2
  refine ⟨Z,subset_union_left,?_,hw,?_,hb _ hz⟩
  · intro z hz' h'
    rcases mem_union.mp hz' with h|h
    · exact False.elim (h' h)
    · exact ht.trans (hW z (mem_inter.mp h).1)
  · exact extend (X:=W) (Z:=Z) h₁ hW
      (union_subset_union Subset.rfl inter_subset_left) hw hn hx hm hc

lemma install (hs : Beacon.Source C J b B) (hc : 10*(b+B) ≤ c)
    (hC : paid e c C) (hD : mature e d) (D : Production e R d)
    (h : Window e s) (hy : ∀ y ∈ Y, y < before s e)
    (hn : ∀ t, sumRep (↑Y) t ≤ budget e) (hP : P.Prime)
    (ho : Opening e s P D.dawn m k) : ∃ Z, Extension e s Y Z := by
  have : Fact P.Prime := ⟨hP⟩
  have : NeZero D.dawn := ⟨(lt_of_lt_of_le (Nat.two_pow_pos _) D.early).ne'⟩
  obtain ⟨hr,ht⟩ := ho.clear h
  have h₁ (y : ℕ) (h' : y ∈ Y) : 2*y < P*D.dawn :=
    (Nat.mul_lt_mul_of_pos_left (hy y h') (by decide : 0 < 2)).trans_le (hr.trans ht)
  have h₂ (y : ℕ) (h' : y ∈ Y) : y < P*D.dawn := by have := h₁ _ h'; omega
  have h₃ : 6 ≤ amp e := le_trans (by decide) h.comfort.1
  obtain ⟨a,F,hF⟩ := bridge hs hc ho.clock h₃ (fun t =>
    (D.peak hD t).trans (room_arc h.start)) h₂ (ho.compact h hy hn)
  have hm (t : ℕ) (ht' : t < 2*endAt s e) (i : ℕ) (hi : i < 3) :=
    payable h hC ho.depth (hF.history t ht' i hi)
  exact attach (W:=load D.cast D.dawn a F) hy hn h₁ ht
    (fun _ hz => load_ge (a:=a) (F:=F) (X:=D.cast) hz)
    (fun _ hz => cover D h ho (a:=a) hF.cover hz)
    (intrinsic hF.cap (D.peak hD) D.dawn a) (fun _ ht' =>
      inherited (X:=D.cast) (a:=a) (F:=F) h₂ hm ht') (total_price hC)

theorem renewable : ∀ᶠ e in atTop, step e := by
  obtain ⟨C,J,b,B,hs⟩ := Beacon.supply
  obtain ⟨c,hc⟩ := exists_nat_ge (10*(b+B))
  filter_upwards [prepared,eventually_paid c C] with e h hC
  obtain ⟨R,d,hd,⟨D⟩⟩ := h
  intro s hw Y hy hn
  obtain ⟨P,m,k,hP,ho⟩ := fresh hw D.late (lt_of_lt_of_le (Nat.two_pow_pos _) D.early)
  exact install hs hc hC hd D hw hy hn hP ho

end Erdos749.Inlet
