import Erdos749.DeltaRuler

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! The two finite arms: an inverse line and a small set blocking
every line. The tail of the latter uses just one parameter per orbit
under the nonzero prime scalars. -/

variable (F : Frame p n) (W : Wheel p n)
variable {u : Circle p n} {x y : Sky p}

def ruler := insert (-W.name 1) ((pond p W.hn).image (fun x => -W.name (x+F.a)))

lemma ruler_size : (ruler F W).card ≤ p^n+1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans_eq (pond_size p W.hn)) _)

lemma in_ruler : u ∈ ruler F W ↔ ∃ a : Line p n, a.label F W = u := by
  constructor
  · intro hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨⟨1,0,one_mem _,zero_mem _,Or.inl one_ne_zero⟩,by simp [Line.label,Line.val]⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ⟨⟨x,1,mem_pond.mp hx,one_mem _,Or.inr one_ne_zero⟩,by simp [Line.label,Line.val]⟩
  rintro ⟨a,rfl⟩
  by_cases hy : a.y = 0
  · apply mem_insert.mpr; left
    let b : Line p n := ⟨1,0,one_mem _,zero_mem _,Or.inl one_ne_zero⟩
    simpa [b,Line.label,Line.val] using a.same F W b (by simp [b,hy])
  apply mem_insert.mpr; right
  have hh := (cell p _).div_mem a.hx a.hy
  let b : Line p n := ⟨a.x/a.y,1,hh,one_mem _,Or.inr one_ne_zero⟩
  exact mem_image.mpr ⟨_,mem_pond.mpr hh,by
    simpa [b,Line.label,Line.val] using (a.same F W b (by dsimp [b]; field_simp)).symm⟩

lemma ruler_cap : Bound (ruler F W) (ruler F W) 2 := by
  intro t
  by_cases he : (meet (ruler F W) (ruler F W) t).Nonempty
  · obtain ⟨z,hz⟩ := he
    have hh : ∀ s ∈ meet (ruler F W) (ruler F W) t,
        ∃ a b : Line p n, a.label F W = s ∧ b.label F W = t-s := by
      intro s hs
      obtain ⟨ha,hb⟩ := mem_meet.mp hs
      obtain ⟨a,ha⟩ := (in_ruler F W).mp ha
      obtain ⟨b,hb⟩ := (in_ruler F W).mp hb
      exact ⟨a,b,ha,hb⟩
    obtain ⟨a,b,ha,hb⟩ := hh _ hz
    refine le_trans (card_le_card ?_) (card_le_two (a:=z) (b:=t-z))
    intro s hs
    obtain ⟨c,d,hc,hd⟩ := hh s hs
    have hr := c.matching F W d a b (by rw [ha,hb,hc,hd,add_sub_cancel,add_sub_cancel])
    simpa [ha,hb,hc] using hr
  simp [mixed,not_nonempty_iff_eq_empty.mp he]

def heads (p : ℕ) [Fact p.Prime] (hn : 0 < n) :=
  ((pond p hn).erase 0).image (fun x => x^(p-1))

lemma mem_heads {hn : 0 < n} (hx : x ∈ heads p hn) : x ∈ cell p n := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (cell p _).pow_mem (mem_pond.mp (mem_erase.mp hy).2) _

lemma tiny (hx : x ∈ cell p 1) : x^p = x := by
  simpa only [orbit,iterateFrobenius_def,pow_one] using turn hx

lemma tiny_move (hx : x ∈ cell p 1) (hx' : x ≠ 0) : x^(p-1) = 1 := by
  apply mul_right_cancel₀ hx'
  rw [pow_sub_one_mul (Fact.out : p.Prime).pos.ne',tiny hx,one_mul]

lemma heads_card (p : ℕ) [Fact p.Prime] (hn : 0 < n) :
    (heads p hn).card*(p-1) ≤ p^n-1 := by
  let U := (pond p hn).erase 0
  let T := (pond p (by decide : 0 < 1)).erase 0
  let f (z : Sky p) := z^(p-1)
  have he : T.card = p-1 := by simp [T,card_erase_of_mem,pond_size]
  have hh : U.card = p^n-1 := by simp [U,card_erase_of_mem,pond_size]
  have hu : Set.MapsTo f (U : Set (Sky p)) (heads p hn) := fun _ h => mem_image_of_mem _ h
  rw [← hh,card_eq_sum_card_fiberwise hu]
  rw [show (heads p hn).card*(p-1) = ∑ _ ∈ heads p hn, (p-1) by simp]
  apply sum_le_sum
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hx',hx⟩ := mem_erase.mp hx
  apply le_trans he.ge
  apply card_le_card_of_injOn (fun a => a*x)
  · intro a ha
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    have hl := mem_pond.mp ha
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨mul_ne_zero ha' hx',mem_pond.mpr
      ((cell p _).mul_mem (cell_grow (one_dvd n) hl) (mem_pond.mp hx))⟩,
      by unfold f; rw [mul_pow,tiny_move hl ha',one_mul]⟩
  exact fun _ _ _ _ h => mul_right_cancel₀ hx' h

def shadow := (heads p W.hn).image (mark F W false)
def screen := piece F W true ∪ shadow F W

lemma shadow_sub : shadow F W ⊆ piece F W false :=
  image_subset_iff.mpr fun _ hx => mem_image_of_mem _ (mem_pond.mpr (mem_heads hx))

lemma screen_size : (screen F W).card ≤ p^n+(p^n-1)/(p-1) := by
  refine (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans_eq (pond_size p W.hn))
    (card_image_le.trans ?_))
  exact (Nat.le_div_iff_mul_le (by have := (Fact.out : p.Prime).two_le; omega : 0 < p-1)).mpr
    (heads_card p W.hn)

lemma screen_cap : Bound (screen F W) (screen F W) (8*p^4) := by
  have h := union_subset_union (Subset.refl (piece F W true)) (shadow_sub F W)
  exact included (both (pieces F W true true) (pieces F W false true)
    (pieces F W true false) (pieces F W false false)) h h (by omega)

end Erdos749.Delta
