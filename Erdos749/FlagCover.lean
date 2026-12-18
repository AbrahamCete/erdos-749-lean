import Erdos749.FlagAlign

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-!
If F has no large slice at a given digit, the number of occupied
prefixes grows by at most 2 q L / |V| when that digit is revealed.
-/

def avoids (F V : Finset ℕ) (q L : ℕ) :=
  ∀ T ⊆ F, selected V q T → T.card ≤ L

lemma representatives (F : Finset ℕ) (t : ℕ) :
    ∃ G ⊆ F, G.card = modCount F t ∧ Set.InjOn (· % t) G := by
  let X := F.image (· % t)
  have he (v) (hv : v ∈ X) : ∃ x ∈ F, x % t = v := mem_image.mp hv
  choose! f h₁ h₂ using he
  refine ⟨X.image f,image_subset_iff.mpr h₁,card_image_of_injOn ?_,?_⟩
  · intro x hx y hy h
    exact (h₂ x hx).symm.trans ((congrArg (· % t) h).trans (h₂ y hy))
  · intro x hx y hy h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact congrArg f ((h₂ u hu).symm.trans (h.trans (h₂ v hv)))

def key (r q : ℕ) (z : Pair) := z.1 % (r*q) + r*z.2

def row (G V : Finset ℕ) (q r n : ℕ) :=
  (G ×ˢ V).filter fun z => key r q z = n

lemma extract (hr : 0 < r) (hi : Set.InjOn (· % (r*q)) G) :
    ∃ T ⊆ G, T.card = (row G V q r n).card ∧ Nonempty (Slice V T q r) := by
  let X := row G V q r n
  let T := X.image Prod.fst
  have he (x) (hx : x ∈ T) : ∃ v ∈ V, x%(r*q)+r*v=n := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hh⟩ := mem_filter.mp hz
    exact ⟨z.2,(mem_product.mp hu).2,hh⟩
  choose! f hm hf using he
  have hg : T ⊆ G := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).1
  refine ⟨T,hg,card_image_of_injOn ?_,⟨⟨n,f,hm,?_,hf⟩⟩⟩
  · intro x hx y hy h
    have hu := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    unfold key at hu
    rw [h] at hu
    exact Prod.ext h (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel hu))
  · intro x hx y hy h
    have hu := (hf _ hx).trans (hf _ hy).symm
    rw [show f x = f y from h] at hu
    exact hi (hg hx) (hg hy) (Nat.add_right_cancel hu)

def bins (F : Finset ℕ) (r q : ℕ) :=
  ((F.image (· % r)) ×ˢ range (2*q)).image fun z => z.1 + r*z.2

lemma key_mem (hr : 0 < r) (hq : 0 < q) (hv : Alphabet V q M)
    {z : Pair} (hz : z ∈ F ×ˢ V) : key r q z ∈ bins F r q := by
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  have ht := Nat.mod_lt z.1 (Nat.mul_pos hr hq)
  have hl : z.1%(r*q)/r < q := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [mul_comm q])
  refine mem_image.mpr ⟨(z.1%r,z.1%(r*q)/r+z.2),mem_product.mpr ⟨mem_image_of_mem _ ha,
    mem_range.mpr (by have := hv.small _ hb; dsimp; omega)⟩,?_⟩
  have hh := Nat.mod_add_div (z.1%(r*q)) r
  rw [Nat.mod_mul_right_mod] at hh
  dsimp [key]
  rw [mul_add,← add_assoc,hh]

end Erdos749.Trap.Flag
