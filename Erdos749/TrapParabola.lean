import Erdos749.TrapRich

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
A large sparse packet at the first possible cap. Its self-pairs
see ordered cap two, and an arbitrary earlier prefix sees mixed cap
one. Counting the diagonal pays for the translation.
-/

lemma single_center (h : ∀ n, ways F F n ≤ 2) (hx : a ∈ F) : ways F F (a+a) ≤ 1 := by
  have hh (p : Pair) (hp : p ∈ solutions F F (a+a)) : p = (a,a) := by
    obtain ⟨⟨hu,hv⟩,he⟩ := mem_solutions.mp hp
    by_contra hn
    have hu' : p.1 ≠ p.2 := fun hh => hn (Prod.ext (by dsimp; omega) (by dsimp; omega))
    have ht : 2 < (solutions F F (a+a)).card := by
      exact two_lt_card_iff.mpr ⟨p,(p.2,p.1),(a,a),hp,
        mem_solutions.mpr ⟨⟨hv,hu⟩,(add_comm _ _).trans he⟩,mem_solutions.mpr ⟨⟨hx,hx⟩,rfl⟩,
        fun h => hu' (congrArg Prod.fst h),hn,by simp; omega⟩
    exact ht.not_ge (h _)
  exact card_le_one.mpr fun _ hp _ hq => (hh _ hp).trans (hh _ hq).symm

lemma support_gain (h : ∀ n, ways F F n ≤ 2) :
    F.card^2+F.card ≤ 2*(support F).card := by
  let Z := F.image (fun a => a+a)
  have he : Z.card = F.card := card_image_of_injOn (by intro a _ b _ h; dsimp at h; omega)
  have hz : Z ⊆ support F := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_support.mpr ⟨u,hu,u,hu,rfl⟩
  have hh (n : ℕ) : ways F F n + (if n ∈ Z then 1 else 0) ≤ 2 := by
    split
    next ht =>
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      exact Nat.add_le_add_right (single_center h ha) 1
    next => exact h _
  have hx : Set.MapsTo Erdos749.total (F ×ˢ F : Finset Pair) (support F) :=
    fun p hp => mem_image_of_mem _ hp
  have hu : F.card^2 = ∑ n ∈ support F, ways F F n := by
    rw [sq,← card_product,card_eq_sum_card_fiberwise hx]
    rfl
  have ht := sum_le_sum (s := support F) (fun n _ => hh n)
  rw [sum_add_distrib,← hu,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hz,
    sum_const,he,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm (support F).card] at ht
  exact ht

open Lift
variable {p : ℕ} [Fact p.Prime]

def scatter (a : ZMod p) (N : ℕ) := translate (traceSet a) (2*N)

lemma scatter_card (a : ZMod p) (N : ℕ) : (scatter a N).card = p := by
  have he : Function.Injective (enc a) := by
    intro x y he
    have hi := congrArg (· / (2*p)) he
    simp only [enc_high] at hi
    exact ZMod.val_injective p hi
  rw [scatter,translate,card_image_of_injective _ (fun x y => Nat.add_right_cancel),
    traceSet,card_image_of_injective _ he,card_univ,ZMod.card]

lemma scatter_range (a : ZMod p) (hx : b ∈ scatter a N) : 2*N ≤ b ∧ b < 2*p^2 + 2*N := by
  obtain ⟨x,hX,rfl⟩ := mem_image.mp hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hX
  have hv := Nat.mul_le_mul_left (2*p) (show u.val+1 ≤ p from u.val_lt)
  unfold enc
  constructor
  · omega
  · linarith only [hv,(a*u^2).val_lt]

lemma scatter_cross (hf : F ⊆ range N) (hn : N ≤ p) (a : ZMod p) (n : ℕ) :
    ways F (scatter a N) n ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨x,b⟩ hx ⟨y,c⟩ hy
  obtain ⟨⟨hxx,hb⟩,he⟩ := mem_solutions.mp hx
  obtain ⟨⟨hyy,hc⟩,hg⟩ := mem_solutions.mp hy
  dsimp only at hxx hb he hyy hc hg
  obtain ⟨b,hB,rfl⟩ := mem_image.mp hb
  obtain ⟨u,_,rfl⟩ := mem_image.mp hB
  obtain ⟨c,hC,rfl⟩ := mem_image.mp hc
  obtain ⟨v,_,rfl⟩ := mem_image.mp hC
  have hl := mem_range.mp (hf hxx)
  have hr := mem_range.mp (hf hyy)
  have hh : u = v := by
    apply ZMod.val_injective p
    have hu := (a*u^2).val_lt
    have hv := (a*v^2).val_lt
    unfold enc at he hg
    rcases lt_trichotomy u.val v.val with h|h|h
    · have := Nat.mul_le_mul_left (2*p) (show u.val+1 ≤ v.val from h)
      linarith
    · exact h
    · have := Nat.mul_le_mul_left (2*p) (show v.val+1 ≤ u.val from h)
      linarith
  subst v
  exact Prod.ext (by dsimp; omega) rfl

end Erdos749.Trap
