import Erdos749.ReedTrade
import Erdos749.ReedRows

/-! A concrete packet and its large, two-to-one subfamily of products. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {B s : Bed} {p q : Word} {d j : ℕ} {R : Type*} [CommRing R] {E : Word →+* R}

def Safe (E : Word →+* R) (B : Bed) := ∀ p : Word, Irreducible p → p ∉ B → IsUnit (E p)

theorem Ripe.safe (h : Ripe B j d s p) (hE : Safe E B) : IsUnit (E (crop s p)) := by
  rw [crop,map_mul,factors,map_prod]
  exact (hE p h.prime (mem_ore.mp h.head).2.2).mul
    (prod_induction E IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i hi => hE i (h.row.good _ hi) (h.row.safe _ hi))

def barn (B : Bed) (j d : ℕ) :=
  (box (d+1)).filter fun z => ∃ s p, Ripe B j d s p ∧ z = crop s p

lemma Ripe.inside (h : Ripe B j d s p) : crop s p ∈ barn B j d := by
  refine mem_filter.mpr ⟨?_,s,p,h,rfl⟩
  rw [mem_box,degree_eq_natDegree h.shape.monic.ne_zero,h.shape.natDegree_eq]
  exact_mod_cast Nat.lt_succ_self _

lemma barn_safe (hE : Safe E B) (hp : p ∈ barn B j d) : IsUnit (E p) := by
  obtain ⟨_,s,p,h,rfl⟩ := mem_filter.mp hp
  exact h.safe hE

theorem barn_packet (B : Bed) (j d : ℕ) : Packet (barn B j d) d (488*j+1) := by
  constructor
  · intro p hp
    obtain ⟨_,s,q,h,rfl⟩ := mem_filter.mp hp
    exact h.shape
  · intro p hp
    obtain ⟨_,s,q,h,rfl⟩ := mem_filter.mp hp
    exact h.support

abbrev Batch := Σ _ : Twin, Word × Word

def tops (B : Bed) (d : ℕ) (x : Twin) :=
  ore B (d-weight x.1) ×ˢ ore B (d-weight x.2)

def payload (z : Batch) := crop z.1.1 z.2.1 * crop z.1.2 z.2.2
def flip (z : Batch) : Batch := ⟨z.1.swap,z.2.swap⟩

structure Loaded (B : Bed) (j d : ℕ) (z : Batch) : Prop where
  left : Ripe B j d z.1.1 z.2.1
  right : Ripe B j d z.1.2 z.2.2
  noTrade : Opposite z.1.1 z.1.2

variable {L : Finset Twin} {z z' : Batch}

lemma loaded (hl : ∀ x ∈ L, Layer B j 0 0 x) (ht : ripeAt j d)
    (hz : z ∈ L.sigma (tops B d)) : Loaded B j d z := by
  obtain ⟨hx,hp⟩ := mem_sigma.mp hz
  obtain ⟨hp,hq⟩ := mem_product.mp hp
  exact ⟨⟨(hl _ hx).left,ht,hp⟩,⟨(hl _ hx).right,ht,hq⟩,(hl _ hx).noTrade⟩

theorem Loaded.shape (h : Loaded B j d z) : (payload z).IsMonicOfDegree (d+d) :=
  h.left.shape.mul h.right.shape

theorem Loaded.inside [Fintype R] (h : Loaded B j d z) (hE : Safe E B) :
    E (payload z) ∈ stock E (barn B j d) :=
  mem_stock.mpr ⟨_,h.left.inside,_,h.right.inside,h.left.safe hE,h.right.safe hE,rfl⟩

theorem Loaded.unique (h : Loaded B j d z) (h' : Loaded B j d z') (he : payload z = payload z') :
    z' = z ∨ z' = flip z := by
  rcases z with ⟨⟨s,t⟩,p,q⟩
  rcases z' with ⟨⟨a,b⟩,u,v⟩
  have hp : Ripe B j d s p := h.left
  have hq : Ripe B j d t q := h.right
  have hu : Ripe B j d a u := h'.left
  have hv : Ripe B j d b v := h'.right
  change crop s p * crop t q = crop a u * crop b v at he
  have hd : p ∣ crop a u * crop b v := he ▸
    (show p ∣ crop s p * crop t q from dvd_mul_of_dvd_left (dvd_mul_right p _) _)
  rcases hp.prime.prime.dvd_or_dvd hd with hd|hd
  · obtain rfl := hp.matched hu hd
    obtain ⟨rfl,rfl,rfl⟩ := positions h.noTrade hp hq hu hv he
    exact Or.inl rfl
  · obtain rfl := hp.matched hv hd
    rw [mul_comm (crop a u)] at he
    obtain ⟨rfl,rfl,rfl⟩ := positions h.noTrade hp hq hv hu he
    exact Or.inr rfl

theorem barn_stored [Fintype R] {f : Word} (D : Station E f) (hE : Safe E B)
    (hl : ∀ x ∈ L, Layer B j 0 0 x) (ht : ripeAt j d) (hd : d+d ≤ f.natDegree) :
    #(L.sigma (tops B d)) ≤ 2 * #(stock E (barn B j d)) := by
  refine card_le_mul_card_image_of_maps_to (f:=fun z => E (payload z))
    (fun z hz => (loaded hl ht hz).inside hE) _ ?_
  intro y _
  let S := (L.sigma (tops B d)).filter fun z => E (payload z) = y
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    have hu := loaded hl ht hz
    refine (card_le_card (t:={z,flip z}) ?_).trans card_le_two
    intro w hw
    obtain ⟨hw,he'⟩ := mem_filter.mp hw
    have hv := loaded hl ht hw
    have hh := D.low (he.trans he'.symm)
    have hq := (recognize D.monic hu.shape hh hd).trans
      (recognize D.monic hv.shape rfl hd).symm
    simpa only [mem_insert,mem_singleton] using hu.unique hv hq
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)).le.trans (Nat.zero_le _)

end Erdos749.Reed
