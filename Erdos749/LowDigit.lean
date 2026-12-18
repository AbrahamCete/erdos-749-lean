import Erdos749.Parabolas

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets.Lift

variable {p : ℕ} [Fact p.Prime]

def modulus (p : ℕ) := 2*p*p
def enc (a u : ZMod p) := (a*u^2).val + 2*p*u.val
def traceSet (a : ZMod p) := univ.image (enc a)
def doubled (a : ZMod p) := traceSet a ∪ translate (traceSet a) p
def digit (L : Slopes p) := L.T.biUnion doubled

lemma prime_pos : 0 < p := (Fact.out : p.Prime).pos
lemma mod_pos : 0 < modulus p := by unfold modulus; have := prime_pos (p := p); positivity
lemma le_mod : 2*p ≤ modulus p := Nat.le_mul_of_pos_right _ prime_pos

lemma enc_high (a u : ZMod p) : enc a u / (2*p) = u.val := by
  have hp := prime_pos (p := p)
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2*p), Nat.div_eq_of_lt
    (by have := (a*u^2).val_lt; omega),zero_add]

lemma enc_cast (a u : ZMod p) : (enc a u : ZMod p) = a*u^2 := by
  simp [enc]

lemma trace_inverse {a : ZMod p} {x : ℕ} (h : x ∈ traceSet a) :
    enc a ((x/(2*p):ℕ) : ZMod p) = x := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  rw [enc_high,ZMod.natCast_zmod_val]

lemma enc_sum (a b u v : ZMod p) :
    ((enc a u + enc b v)/(2*p):ℕ) = u.val + v.val := by
  have he : enc a u + enc b v =
      (a*u^2).val + (b*v^2).val + 2*p*(u.val+v.val) := by unfold enc; ring
  have hp := prime_pos (p := p)
  rw [he,Nat.add_mul_div_left _ _ (by omega : 0 < 2*p),Nat.div_eq_of_lt
    (by have := (a*u^2).val_lt; have := (b*v^2).val_lt; omega),zero_add]

theorem trace_bound {a b : ZMod p} (h : a+b ≠ 0) (n : ℕ) :
    ways (traceSet a) (traceSet b) n ≤ 2 := by
  apply le_trans _ (two_roots h ((n/(2*p):ℕ):ZMod p) (n:ZMod p))
  refine card_le_card_of_injOn (fun z : Pair => ((z.1/(2*p):ℕ):ZMod p)) ?_ ?_
  · intro z hz
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    obtain ⟨u,_,hu⟩ := mem_image.mp hx
    obtain ⟨v,_,hv⟩ := mem_image.mp hy
    dsimp only
    rw [← he,← hu,← hv,enc_sum,enc_high,Nat.cast_add,Nat.cast_add,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,add_sub_cancel_left,enc_cast,enc_cast]
  · intro z hz w hw he
    obtain ⟨⟨hx,_⟩,hs⟩ := mem_solutions.mp hz
    obtain ⟨⟨hy,_⟩,ht⟩ := mem_solutions.mp hw
    have hh := (trace_inverse hx).symm.trans ((congrArg (enc a) he).trans (trace_inverse hy))
    exact Prod.ext hh (by omega)

lemma doubled_bound {a b : ZMod p} (h : a+b ≠ 0) (n : ℕ) :
    ways (doubled a) (doubled b) n ≤ 8 := by
  unfold doubled
  apply (ways_union_left _ _ _ _).trans
  refine Nat.add_le_add (show _ ≤ 4 from ?_) (show _ ≤ 4 from ?_)
  · exact (ways_union _ _ _ _).trans (Nat.add_le_add (trace_bound h n)
      (ways_translate (trace_bound h) _ _))
  · apply (ways_union _ _ _ _).trans
    rw [ways_comm _ (traceSet b)]
    exact Nat.add_le_add (ways_translate (trace_bound (by rw [add_comm]; exact h)) _ _)
      (ways_translates (trace_bound h) _ _ _)

lemma digit_bound (L : Slopes p) (n : ℕ) : ways (digit L) (digit L) n ≤ 72 := by
  unfold digit
  apply (ways_biUnion _ _ _ _).trans
  have hh (a) (ha : a ∈ L.T) : ways (L.T.biUnion doubled) (doubled a) n ≤ 24 := by
    rw [ways_comm]
    apply (ways_biUnion _ _ _ _).trans
    apply (sum_le_sum (s := L.T) fun b hb => doubled_bound (L.regular a ha b hb) n).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ L.card
  apply (sum_le_sum hh).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ L.card

lemma mem_doubled {a : ZMod p} {n : ℕ} :
    n ∈ doubled a ↔ ∃ u : ZMod p, ∃ i : ℕ, i ≤ 1 ∧ enc a u + p*i = n := by
  rw [doubled, mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨u,_,rfl⟩ := mem_image.mp h
      exact ⟨u,0,by decide,by simp⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      exact ⟨u,1,le_rfl,by simp⟩
  · rintro ⟨u,i,hi,rfl⟩
    have hh : enc a u ∈ traceSet a := mem_image.mpr ⟨_,mem_univ _,rfl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl
    · left; simpa
    · right; exact mem_image.mpr ⟨_,hh,by simp⟩

lemma digit_range (L : Slopes p) : digit L ⊆ range (modulus p) := by
  intro n hn
  obtain ⟨a,_,hn⟩ := mem_biUnion.mp hn
  obtain ⟨u,i,hi,rfl⟩ := mem_doubled.mp hn
  have ht := Nat.mul_le_mul_left p hi
  have hv := Nat.mul_le_mul_left (2*p) (show u.val+1 ≤ p from u.val_lt)
  apply mem_range.mpr
  unfold enc modulus
  linarith only [ht,hv,(a*u^2).val_lt]

end Erdos749.Packets.Lift
