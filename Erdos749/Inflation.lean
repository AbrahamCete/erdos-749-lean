import Erdos749.Modulo

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets.Lift

variable {p : ℕ} [Fact p.Prime]

/-!
One outer digit regardless of the number of scales. We keep both
possible carries together, costing exactly a factor two in multiplicity.
-/

def inflate (L : Slopes p) (D : Finset ℕ) :=
  D.biUnion (fun d => translate (digit L) (modulus p * d))

variable {L : Slopes p} {D E : Finset ℕ} {a b k n M : ℕ}

lemma mem_inflate :
    n ∈ inflate L D ↔ n % modulus p ∈ digit L ∧ n / modulus p ∈ D := by
  constructor
  · intro hn
    obtain ⟨d,hd,ht⟩ := mem_biUnion.mp hn
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    have hl := mem_range.mp (digit_range L hr)
    rw [Nat.add_mul_div_left _ _ mod_pos, Nat.div_eq_of_lt hl,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]
    exact ⟨hr,hd⟩
  · rintro ⟨hr,hd⟩
    exact mem_biUnion.mpr ⟨_,hd,mem_image.mpr ⟨_,hr,Nat.mod_add_div _ _⟩⟩

lemma inflate_mono (L : Slopes p) (h : D ⊆ E) : inflate L D ⊆ inflate L E := by
  intro n hn
  obtain ⟨h₁,h₂⟩ := mem_inflate.mp hn
  exact mem_inflate.mpr ⟨h₁,h h₂⟩

lemma inflate_range (L : Slopes p) (h : D ⊆ range M) :
    inflate L D ⊆ range (M * modulus p) := by
  intro n hn
  rw [mem_range,← Nat.div_lt_iff_lt_mul mod_pos]
  exact mem_range.mp (h (mem_inflate.mp hn).2)

def unpack (q : ℕ) (z : Pair) : Pair × Pair := ((z.1/q,z.2/q),(z.1%q,z.2%q))

lemma unpack_inj (q : ℕ) : Function.Injective (unpack q) := by
  intro z w h
  simp only [unpack,Prod.mk.injEq] at h
  apply Prod.ext
  · have hh := Nat.mod_add_div z.1 q
    rw [h.1.1,h.2.1] at hh
    exact hh.symm.trans (Nat.mod_add_div w.1 q)
  · have hh := Nat.mod_add_div z.2 q
    rw [h.1.2,h.2.2] at hh
    exact hh.symm.trans (Nat.mod_add_div w.2 q)

def cell (L : Slopes p) (D E : Finset ℕ) (u v : ℕ) :=
  solutions D E u ×ˢ solutions (digit L) (digit L) v

lemma cell_card (L : Slopes p) (h : ∀ s, ways D E s ≤ k) (u v : ℕ) :
    (cell L D E u v).card ≤ k*72 :=
  (card_product _ _).le.trans (Nat.mul_le_mul (h u) (digit_bound L v))

lemma unpack_mem {z : Pair} (hz : z ∈ solutions (inflate L D) (inflate L E) n) :
    unpack (modulus p) z ∈ cell L D E (n/modulus p) (n%modulus p) ∪
      cell L D E (n/modulus p-1) (n%modulus p+modulus p) := by
  let q := modulus p
  obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hz
  obtain ⟨ha,hb⟩ := mem_inflate.mp hx
  obtain ⟨hc,hd⟩ := mem_inflate.mp hy
  have hh := two_carries z.1 z.2 mod_pos (b := modulus p)
  rw [he] at hh
  have hr : z.1%q + z.2%q + q*(z.1/q + z.2/q) = n%q + q*(n/q) := by
    rw [Nat.mod_add_div,← he,mul_add]
    linarith only [Nat.mod_add_div z.1 q,Nat.mod_add_div z.2 q]
  change n/q = _ ∨ n/q = _ at hh
  simp only [unpack,mem_union,cell,mem_product,mem_solutions]
  rcases hh with h|h
  · rw [h] at hr
    exact Or.inl ⟨⟨⟨hb,hd⟩,h.symm⟩,⟨⟨ha,hc⟩,Nat.add_right_cancel hr⟩⟩
  · rw [h,mul_add q _ 1,mul_one] at hr
    refine Or.inr ⟨⟨⟨hb,hd⟩,by rw [h,Nat.add_sub_cancel]⟩,⟨⟨ha,hc⟩,?_⟩⟩
    change z.1%q + z.2%q = n%q + q
    linarith only [hr]

theorem inflate_bound (L : Slopes p) (h : ∀ s, ways D E s ≤ k) (n : ℕ) :
    ways (inflate L D) (inflate L E) n ≤ 144*k := by
  refine le_trans (card_le_card_of_injOn (unpack (modulus p)) (fun _ hz => unpack_mem hz)
    (unpack_inj _).injOn) ?_
  apply (card_union_le _ _).trans
  exact (Nat.add_le_add (cell_card L h _ _) (cell_card L h _ _)).trans_eq (by ring)

end Erdos749.Packets.Lift
