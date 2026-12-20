import Erdos749.TimberInk
import Mathlib.Algebra.Field.ZMod

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def Sidon {G : Type} [Add G] (S : Finset G) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x+y = u+v → x = u ∨ x = v

lemma Sidon.cap {G : Type} [AddCommGroup G] {S : Finset G} (h : Sidon S) : Bound S S 2 := by
  intro z
  unfold mixed
  rcases (meet S S z).eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he]
  apply le_trans _ (card_le_two (a := a) (b := z-a))
  apply card_le_card
  intro x hx
  obtain ⟨hl,hu⟩ := mem_meet.mp hx
  obtain ⟨ha',hb⟩ := mem_meet.mp ha
  have hh := h _ hl _ hu _ ha' _ hb (by rw [add_sub_cancel, add_sub_cancel])
  simpa only [mem_insert,mem_singleton] using hh

lemma Sidon.cross {G : Type} [AddCommGroup G] {S U V : Finset G} (h : Sidon S)
    (hu : U ⊆ S) (hv : V ⊆ S) (hd : Disjoint U V) : Bound U V 1 := by
  intro z
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := mem_meet.mp hx
  obtain ⟨h₃,h₄⟩ := mem_meet.mp hy
  rcases h _ (hu h₁) _ (hv h₂) _ (hu h₃) _ (hv h₄)
    (by rw [add_sub_cancel, add_sub_cancel]) with he|he
  · exact he
  exact (disjoint_left.mp hd h₁ (he.symm ▸ h₄)).elim

variable [Fact p.Prime]

def arc (x : ZMod p) := 2*p*x.val+(x^2).val
def symbol (w : ℕ) (x : ZMod p) : Word w := (arc x : Word w)

lemma arc_bound (x : ZMod p) : arc x < 2*p*p := by
  have hh := Nat.mul_le_mul_left (2*p) (show x.val+1 ≤ p from x.val_lt)
  have := (x^2).val_lt
  rw [mul_add,mul_one] at hh
  unfold arc
  omega

lemma sum_arc {x y u v : ZMod p} (h : arc x+arc y = arc u+arc v) :
    x+y = u+v ∧ x^2+y^2 = u^2+v^2 := by
  have decomp (a b : ZMod p) :
      arc a + arc b = (a^2).val + (b^2).val + 2*p*(a.val+b.val) := by unfold arc;ring
  have lt (a b : ZMod p) : (a^2).val + (b^2).val < 2*p := by
    have := (a^2).val_lt; have := (b^2).val_lt;omega
  have hs := congrArg (· / (2*p)) h
  have hp := Fact.out (p := p.Prime) |>.pos
  rw [decomp,decomp,Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (lt ..),
    Nat.div_eq_of_lt (lt ..),zero_add,zero_add] at hs
  rw [decomp,decomp,hs] at h
  have he := Nat.add_right_cancel h
  constructor
  · simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod p) hs
  · simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod p) he

lemma split_arc (hp : 2 < p) {x y u v : ZMod p} (h : arc x+arc y = arc u+arc v) :
    x = u ∨ x = v := by
  obtain ⟨hl,hq⟩ := sum_arc h
  have ht : (2:ZMod p) ≠ 0 := by
    intro he
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    exact hp.not_ge (Nat.le_of_dvd (by decide) hh)
  have he : 2 * ((x-u)*(x-v)) = 0 := by
    linear_combination hq + (x-y-u-v)*hl
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht) with hh|hh
  · exact Or.inl (sub_eq_zero.mp hh)
  exact Or.inr (sub_eq_zero.mp hh)


lemma agrees (hp : 2*p ≤ 2^w) {x y u v : ZMod p}
    (h : symbol w x + symbol w y = symbol w u + symbol w v) :
    arc x + arc y = arc u + arc v := by
  have ht := Nat.pow_le_pow_left hp 2
  rw [← pow_mul,mul_comm w 2,pow_mul] at ht
  have he (a b : ZMod p) : arc a + arc b < 4^w := by
    refine lt_of_lt_of_le ?_ ht
    nlinarith [arc_bound a,arc_bound b]
  rw [symbol,symbol,symbol,symbol,← Nat.cast_add,← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (he ..),Nat.mod_eq_of_lt (he ..)] at h
  exact h

lemma alphabet (p w : ℕ) [Fact p.Prime] (hp : 2 < p) (h : 2*p ≤ 2^w) :
    ∃ S : Finset (Word w), S.card = p ∧ Sidon S := by
  have hi : Injective (symbol w (p := p)) := by
    intro x y he
    have hh := agrees h (congrArg (· + symbol w (0:ZMod p)) he)
    exact add_right_cancel (sum_arc hh).1
  refine ⟨univ.image (symbol w (p := p)), ?_, ?_⟩
  · rw [card_image_of_injective _ hi,card_univ,ZMod.card]
  · intro x hx y hy u hu v hv he
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,rfl⟩ := mem_image.mp hy
    obtain ⟨_,_,rfl⟩ := mem_image.mp hu
    obtain ⟨_,_,rfl⟩ := mem_image.mp hv
    exact (split_arc hp (agrees h he)).imp (congrArg _) (congrArg _)

end Erdos749.Timber
