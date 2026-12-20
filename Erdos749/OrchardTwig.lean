import Erdos749.OrchardCut

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}

def twigs (T S : Stage c) (u : Leaf) := (welds T S).filter fun l => l.Inside u

lemma in_twigs : l ∈ twigs T S u ↔ l ∈ welds T S ∧ l.Inside u := mem_filter

lemma lift_width (hu : u ∈ welds T S) (hl : l ∈ T.front) (hv : l.Inside u)
    (hd : Dyad d) (hlo : l.b < d) (hhi : d ≤ u.b) :
    d ∈ (twigs T S u).image Leaf.b := by
  let v := locate d l.a
  have hh := in_welds.mp hu
  have hi : l.Hit l.a := ⟨le_rfl, Nat.lt_add_of_pos_right (in_front.mp hl).1.bin.pos⟩
  have hl' : l.Inside v := (in_front.mp hl).1.bin.inside (locate_binary hd _)
    hlo.le hi (locate_hit hd.pos _)
  have hv' : v.Inside u := (locate_binary hd _).inside hh.1.bin
    hhi (locate_hit hd.pos _) (hv.hit hi)
  have hn : ¬ Done T v := fun h =>
    hlo.ne (congrArg Leaf.b ((in_front.mp hl).2 _ h hl'))
  exact mem_image.mpr ⟨v, in_twigs.mpr ⟨in_welds.mpr
    ⟨hh.1.down (locate_binary hd _) hv', hv'.2.trans hh.2.1, hn⟩, hv'⟩, rfl⟩

lemma Near.height (h : Near T S) (hu : u ∈ welds T S)
    (hl : l ∈ T.front) (hv : l.Inside u) :
    u.b ≤ l.b * (2 * (twigs T S u).card) := by
  let V := (twigs T S u).image Leaf.b
  have hb : u.b ∈ V := mem_image.mpr ⟨u, in_twigs.mpr ⟨hu, u.self⟩, rfl⟩
  have hc : V.card ≤ (twigs T S u).card := card_image_le
  have hp := (card_pos.mpr ⟨_, hb⟩).trans_le hc
  by_cases hh : u.b ≤ 2 * l.b
  · exact hh.trans (by nlinarith [Nat.mul_le_mul_left (2 * l.b) hp])
  have ht := (in_front.mp hl).1.bin
  have hh' : 2 * l.b < u.b := lt_of_not_ge hh
  have hb' : 2 * l.b ∈ V :=
    lift_width hu hl hv ht.power.double (by have := ht.pos; omega) hh'.le
  have h2 : 2 ≤ (twigs T S u).card :=
    (one_lt_card.mpr ⟨_, hb', _, hb, hh'.ne⟩).trans_le hc
  have h4 : u.b ≤ 4 * l.b := by
    by_contra! h4
    have hh4 : 4 * l.b ∈ V := lift_width hu hl hv (by
      simpa only [← mul_assoc, show (2 : ℕ) * 2 = 4 by decide] using ht.power.double.double)
      (by have := ht.pos; omega) h4.le
    have ha : ({u.b, 4 * l.b, 2 * l.b} : Finset ℕ) ⊆ V := by
      simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hb, hh4, hb'⟩
    have hz := (card_le_card ha).trans (hc.trans
      ((card_le_card (filter_subset _ _)).trans h.weld_count))
    have := ht.pos
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_singleton] at hz
    omega
  exact h4.trans (by nlinarith [Nat.mul_le_mul_left (2 * l.b) h2])

lemma Near.units (h : Near T S) (hu : u ∈ welds T S) (hu' : u ∈ S.front) :
    ∃ d r : ℕ, Dyad d ∧ d * r = u.b ∧ r ≤ 2 * (twigs T S u).card ∧
      r ≤ 4 ∧ Grid d u T.front := by
  let V := T.front.filter (fun l => l.Inside u)
  have hh := in_welds.mp hu
  have hi : u.Hit u.a := ⟨le_rfl, Nat.lt_add_of_pos_right hh.1.bin.pos⟩
  obtain ⟨l, hl, hv, -⟩ := h.older hu' hh.2.1 hi
  obtain ⟨a, ha, hm⟩ := V.exists_min_image Leaf.b ⟨l, mem_filter.mpr ⟨hl, hv⟩⟩
  obtain ⟨ha', hv'⟩ := mem_filter.mp ha
  have hb := (in_front.mp ha').1.bin
  have hd := hb.power.dvd hh.1.bin.power hv'.length
  obtain ⟨r, hr⟩ := hd
  have hre : r ≤ 2 * (twigs T S u).card :=
    Nat.le_of_mul_le_mul_left (hr.ge.trans (h.height hu ha' hv')) hb.pos
  have hw : (twigs T S u).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans h.weld_count
  refine ⟨a.b, r, hb.power, hr.symm, hre, by omega, ?_⟩
  intro b h' hb'
  have hl' := (in_front.mp h').1.bin
  have hh' := hb.power.dvd hl'.power (hm b (mem_filter.mpr ⟨h', hb'⟩))
  exact ⟨Nat.dvd_sub (hh'.trans hl'.base) ((dvd_of_mul_right_eq _ hr.symm).trans
    hh.1.bin.base), hh'⟩

end Erdos749.Orchard
