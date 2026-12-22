import Erdos749.TideWave

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
/-! A short window is amplified by two thin sets of translates.
The cap loss is linear, not quadratic, in the window length. -/

def offsets (L : ℕ) : Finset ℕ :=
  range (L.sqrt+1) ∪ (range (L.sqrt+1)).image ((L.sqrt+1)*·)

def liftBy (A : Set ℕ) (U : Finset ℕ) := A + (U : Set ℕ)

def raise (A : Set ℕ) (L : ℕ) := liftBy A (offsets L)

lemma offsets_sq (hl : 0 < L) : (offsets L).card ^ 2 ≤ 16*L := by
  have hh : (offsets L).card ≤ L.sqrt+1+(L.sqrt+1) := by
    refine (card_union_le ..).trans ?_
    rw [card_range]
    exact Nat.add_le_add_left (card_image_le.trans (card_range _).le) _
  have he := Nat.sqrt_pos.mpr hl
  have hl' : (offsets L).card ≤ 4*L.sqrt := by omega
  calc
    _ ≤ (4*L.sqrt)^2 := Nat.pow_le_pow_left hl' _
    _ = 16 * (L.sqrt*L.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le _)

lemma runway (hi : i < L) :
    ∃ a ∈ offsets L, ∃ b ∈ offsets L, a+b=i := by
  let m := L.sqrt + 1
  have hm : 0 < m := Nat.succ_pos _
  have hx : i / m < m := (Nat.div_lt_iff_lt_mul hm).mpr
    (hi.trans (Nat.lt_succ_sqrt _))
  exact ⟨i%m,mem_union_left _ (mem_range.mpr (Nat.mod_lt _ hm)),m*(i/m),
    mem_union_right _ (mem_image.mpr ⟨i/m,mem_range.mpr hx,rfl⟩),
    Nat.mod_add_div i m⟩

lemma cover (hi : i < L) (hx : n ∈ A+A) :
    n+i ∈ raise A L + raise A L := by
  obtain ⟨x,hx',y,hy,rfl⟩ := Set.mem_add.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := runway hi
  exact Set.mem_add.mpr ⟨x+a,Set.mem_add.mpr ⟨x,hx',a,ha,rfl⟩,
    y+b,Set.mem_add.mpr ⟨y,hy,b,hb,rfl⟩,by omega⟩

theorem transfer (A : Set ℕ) (U : Finset ℕ) (t : ℕ) :
    sumRep (liftBy A U) t ≤ ∑ p ∈ U ×ˢ U, sumRep A (t-(p.1+p.2)) := by
  let R (p : Pair) :=
    (fibers A (t-(p.1+p.2))).image fun q => (q.1+p.1,q.2+p.2)
  have he : fibers (liftBy A U) t ⊆ (U ×ˢ U).biUnion R := by
    rintro ⟨x,y⟩ hp
    obtain ⟨ht,hx,hy⟩ := mem_fibers.mp hp
    obtain ⟨x',hx',a,ha,ex⟩ := Set.mem_add.mp hx
    obtain ⟨y',hy',b,hb,ey⟩ := Set.mem_add.mp hy
    refine mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,mem_image.mpr
      ⟨(x',y'),mem_fibers.mpr ⟨?_,hx',hy'⟩,Prod.ext ex ey⟩⟩
    simp only at ht ex ey ⊢
    omega
  rw [sumRep_eq]
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  exact sum_le_sum fun p _ => by rw [sumRep_eq]; exact card_image_le

theorem price (hl : 0 < L) (h : ∀ t, sumRep A t ≤ C) (t : ℕ) :
    sumRep (raise A L) t ≤ 16*L*C := by
  apply (transfer A (offsets L) t).trans
  refine (sum_le_sum (g:=fun _ => C) fun _ _ => h _).trans ?_
  rw [sum_const, smul_eq_mul, card_product, ← sq]
  exact Nat.mul_le_mul_right _ (offsets_sq hl)

end Erdos749.Tide
