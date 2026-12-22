import Erdos749.SoundKey

/-! Composition of quotient fibres. Choices are made from the
bottom up, so errors add, rather than multiplying by the low peak. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
variable {n m t a b u v x y : ℕ} {X Y : Finset ℕ}
    {F G : ℕ → Finset ℕ} {ε δ : ℝ}


def tower (n : ℕ) (X : Finset ℕ) (F : ℕ → Finset ℕ) :=
  X.biUnion fun i => (F i).image fun u => i+n*u

lemma in_tower (ha : a ∈ X) (hu : u ∈ F a) : a+n*u ∈ tower n X F :=
  mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨u,hu,rfl⟩⟩

lemma from_tower (hx : x ∈ tower n X F) :
    ∃ a ∈ X, ∃ u ∈ F a, x = a+n*u := by
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact ⟨a,ha,u,hu,rfl⟩

lemma below_product (ha : a < n) (hu : u < m) : a+n*u < n*m := by
  have hh := Nat.mul_le_mul_left n hu
  rw [Nat.mul_succ] at hh
  omega

lemma tower_inside (hX : X ⊆ range n) (hF : ∀ a ∈ X, F a ⊆ range m) :
    tower n X F ⊆ range (n*m) := by
  intro x hx
  obtain ⟨a,ha,u,hu,rfl⟩ := from_tower hx
  exact mem_range.mpr (below_product (mem_range.mp (hX ha)) (mem_range.mp (hF _ ha hu)))

lemma tight_eq (hx : x < m) (hy : y < m) (ht : x ≡ y [MOD m]) : x=y := by
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using ht

lemma turn_back (hx : x < m) (t : ℕ) : x + turn m t x ≡ t [MOD m] :=
  (turn_iff hx (turn_lt (by omega : 0 < m) t x) t).mp rfl

lemma descend (hm : 0 < m) (ht : t%n = (a+b)%n)
    (hu : u+v ≡ turn m (t/n) (((a+b)/n)%m) [MOD m]) :
    a+n*u + (b+n*v) ≡ t [MOD n*m] := by
  have hh := ((Nat.mod_modEq ((a+b)/n) m).symm.add hu).trans
    (turn_back (Nat.mod_lt _ hm) (t/n))
  rw [show a+n*u + (b+n*v) = (a+b)%n+n*((a+b)/n+(u+v)) by
    rw [mul_add n,← add_assoc ((a+b)%n),Nat.mod_add_div]; ring]
  exact ((hh.mul_left' n).add_left _).trans
    (by rw [← ht,Nat.mod_add_div])

def gapRow (n m i : ℕ) (X Y : Finset ℕ) :=
  (blanks (n*m) X Y).filter fun t => t%n = i

lemma gapRow_le (hn : 0 < n) (i : ℕ) : #(gapRow n m i X Y) ≤ m := by
  conv_rhs => rw [← card_range m]
  refine card_le_card_of_injOn (fun t => t/n) ?_ ?_
  · intro t ht
    rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul hn,mul_comm]
    exact mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1
  · intro t ht s hs he
    change t/n=s/n at he
    calc
      _ = t%n+n*(t/n) := (Nat.mod_add_div ..).symm
      _ = s%n+n*(s/n) := by rw [(mem_filter.mp ht).2,(mem_filter.mp hs).2,he]
      _ = s := Nat.mod_add_div ..

lemma gapRow_hit (hn : 0 < n) (hm : 0 < m) {i : ℕ}
    (ha : a ∈ X) (hb : b ∈ Y) (hz : a+b ≡ i [MOD n]) (hi : i < n) :
    #(gapRow n m i (tower n X F) (tower n Y G)) ≤ #(blanks m (F a) (G b)) := by
  let k := ((a+b)/n)%m
  have hk := Nat.mod_lt ((a+b)/n) hm
  refine card_le_card_of_injOn (fun t => turn m (t/n) k) ?_ ?_
  · intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    have hu : t%n = (a+b)%n := by rw [he,show (a+b)%n = i%n from hz,Nat.mod_eq_of_lt hi]
    refine mem_filter.mpr ⟨mem_range.mpr (turn_lt hm ..),?_⟩
    rintro ⟨⟨u,v⟩,h⟩
    obtain ⟨hu',hv',h⟩ := mem_ways.mp h
    exact (mem_filter.mp ht).2 ⟨_,mem_ways.mpr ⟨in_tower ha hu',in_tower hb hv',descend hm hu h⟩⟩
  · intro t ht s hs he
    have hq : t/n ≡ s/n [MOD m] :=
      (turn_back hk (t/n)).symm.trans (by rw [show turn m (t/n) k=turn m (s/n) k from he]; exact turn_back hk (s/n))
    have hr : ∀ x ∈ gapRow n m i (tower n X F) (tower n Y G), x/n < m := by
      intro x hx
      rw [Nat.div_lt_iff_lt_mul hn,mul_comm]
      exact mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1
    have hc := tight_eq (hr t ht) (hr s hs) hq
    calc
      _ = t%n+n*(t/n) := (Nat.mod_add_div ..).symm
      _ = s%n+n*(s/n) := by rw [(mem_filter.mp ht).2,(mem_filter.mp hs).2,hc]
      _ = s := Nat.mod_add_div ..

theorem tower_near (hn : 0 < n) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hx : Near n X Y ε) (hf : ∀ a ∈ X, ∀ b ∈ Y, Near m (F a) (G b) δ) :
    Near (n*m) (tower n X F) (tower n Y G) (ε+δ) := by
  let L := tower n X F
  let U := tower n Y G
  let cost (i : ℕ) := if (ways n X Y i).Nonempty then (0:ℝ) else m
  have hc : ∑ i ∈ range n, cost i = #(blanks n X Y) * (m:ℝ) := by
    unfold cost blanks
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    simp only [ite_not]
  have he (i : ℕ) (hi : i ∈ range n) :
      (#(gapRow n m i L U) : ℝ) ≤ cost i + m * δ := by
    unfold cost
    split
    · next hh =>
      obtain ⟨⟨a,b⟩,hp⟩ := hh
      obtain ⟨ha,hb,hz⟩ := mem_ways.mp hp
      rw [zero_add]
      exact (Nat.cast_le.mpr (gapRow_hit hn hm ha hb hz (mem_range.mp hi))).trans
        (hf a ha b hb)
    · exact (Nat.cast_le.mpr (gapRow_le hn _)).trans (le_add_of_nonneg_right (by positivity))
  have hs : Set.MapsTo (fun t => t%n) ↑(blanks (n*m) L U) ↑(range n) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hn)
  unfold Near at hx ⊢
  rw [card_eq_sum_card_fiberwise hs,Nat.cast_sum]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,hc,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  nlinarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) m)]

end Erdos749.Sound
