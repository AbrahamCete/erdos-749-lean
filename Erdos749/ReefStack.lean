import Erdos749.ReefDial

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

/-- A raw digit can extend beyond its declared radix. Only injectivity
of the residue and the cap on residue sums will enter the accounting. -/
def Separate (R : ℕ) (X : Finset ℕ) := ∀ x ∈ X, ∀ y ∈ X, x ≡ y [MOD R] → x = y
def stack (R : ℕ) (X Y : Finset ℕ) :=
  (X ×ˢ Y).image fun t => t.1+R*t.2

variable {X Y U V : Finset ℕ} {a b x y : ℕ}

lemma Separate.of_sits (h : Sits R X) : Separate R X :=
  fun _ hx _ hy he => he.eq_of_lt_of_lt (h _ hx) (h _ hy)

lemma stack_mem :
    x ∈ stack R X Y ↔ ∃ z ∈ X, ∃ t ∈ Y, z+R*t=x := by
  simp only [stack,mem_image,Prod.exists,mem_product]
  aesop

lemma stack_size (h : Separate R X) (hr : 0 < R) :
    (stack R X Y).card = X.card * Y.card := by
  rw [stack,card_image_of_injOn,card_product]
  intro z hz t ht he
  change z.1 + R*z.2 = t.1+R*t.2 at he
  have he' : z.1 ≡ t.1 [MOD R] := by
    have := congrArg (· % R) he
    simpa [Nat.ModEq] using this
  have hz' := h _ (mem_product.mp hz).1 _ (mem_product.mp ht).1 he'
  rw [hz'] at he
  exact Prod.ext hz' (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel he))

lemma stack_separate (hr : 0 < R) (h : Separate R X) (g : Separate M Y) :
    Separate (R*M) (stack R X Y) := by
  intro u hu v hv he
  obtain ⟨x,hx,y,hy,rfl⟩ := stack_mem.mp hu
  obtain ⟨a,ha,b,hb,rfl⟩ := stack_mem.mp hv
  have hx' : x ≡ a [MOD R] := by
    simpa [Nat.ModEq] using he.of_dvd (dvd_mul_right R M)
  obtain rfl := h _ hx _ ha hx'
  rw [g y hy b hb (Nat.ModEq.mul_left_cancel' hr.ne' (he.add_left_cancel' _))]

lemma stack_sits (hr : Sits R X) (hm : Sits M Y) : Sits (R*M) (stack R X Y) := by
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := stack_mem.mp hu
  have hh := Nat.mul_le_mul_left R (show y+1 ≤ M from hm _ hy)
  rw [Nat.mul_succ] at hh
  have := hr _ hx
  omega

lemma stack_assoc (R M : ℕ) (X Y U : Finset ℕ) :
    stack (R*M) (stack R X Y) U = stack R X (stack M Y U) := by
  ext a
  constructor
  · intro h
    obtain ⟨x,hx,u,hu,rfl⟩ := stack_mem.mp h
    obtain ⟨x,hx',y,hy,rfl⟩ := stack_mem.mp hx
    exact stack_mem.mpr ⟨x,hx',_,stack_mem.mpr ⟨y,hy,u,hu,rfl⟩,by ring⟩
  · intro h
    obtain ⟨x,hx,u,hu,rfl⟩ := stack_mem.mp h
    obtain ⟨y,hy,u,hu',rfl⟩ := stack_mem.mp hu
    exact stack_mem.mpr ⟨_,stack_mem.mpr ⟨x,hx,y,hy,rfl⟩,u,hu',by ring⟩

lemma rich_stack (hr : 0 < R) (h : Separate R X) (hx : Rich R X B) (hy : Rich M Y K) :
    Rich (R*M) (stack R X Y) (B*K) := by
  unfold Rich
  rw [stack_size h hr,mul_pow]
  exact (Nat.mul_le_mul hx hy).trans_eq (by ring)

lemma Calm.stack (hr : 0 < R) (h : Calm R X U B) (g : Calm M Y V K) :
    Calm (R*M) (Reef.stack R X Y) (Reef.stack R U V) (B*K) := by
  intro T
  let L := receipts R X U T
  let H (u : ℕ × ℕ) := (Y ×ˢ V).filter fun z =>
    u.1+u.2+R*(z.1+z.2) ≡ T [MOD R*M]
  have hh (u) : (H u).card ≤ K := by
    by_cases hn : (H u).Nonempty
    · obtain ⟨z,hz⟩ := hn
      apply le_trans _ (g (z.1+z.2))
      apply card_le_card
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      have hh := he.trans (mem_filter.mp hz).2.symm
      exact mem_filter.mpr ⟨hy,Nat.ModEq.mul_left_cancel' hr.ne' (hh.add_left_cancel' _)⟩
    · rw [not_nonempty_iff_eq_empty.mp hn]; simp
  let join (u z : ℕ × ℕ) := (u.1+R*z.1,u.2+R*z.2)
  have incl : receipts (R*M) (Reef.stack R X Y) (Reef.stack R U V) T ⊆
      L.biUnion fun u => (H u).image (join u) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨⟨hx,hy⟩,he⟩ := receipts_mem.mp hxy
    change x+y ≡ T [MOD R*M] at he
    obtain ⟨a,ha,b,hb,hx'⟩ := stack_mem.mp hx
    obtain ⟨c,hc,d,hd,hy'⟩ := stack_mem.mp hy
    change a+R*b=x at hx'
    change c+R*d=y at hy'
    subst x y
    rw [show (a+R*b)+(c+R*d)=a+c+R*(b+d) by ring] at he
    have hl : a+c ≡ T [MOD R] := by
      simpa [Nat.ModEq] using he.of_dvd (dvd_mul_right R M)
    exact mem_biUnion.mpr ⟨(a,c),receipts_mem.mpr ⟨⟨ha,hc⟩,hl⟩,
      mem_image.mpr ⟨(b,d),mem_filter.mpr ⟨mem_product.mpr ⟨hb,hd⟩,he⟩,rfl⟩⟩
  exact (card_le_card incl).trans ((card_biUnion_le_card_mul _ _ K
    (fun u _ => card_image_le.trans (hh u))).trans (Nat.mul_le_mul_right K (h T)))

end Erdos749.Reef
