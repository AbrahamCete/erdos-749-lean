import Erdos749.ShardTriple
import Erdos749.PulseRows

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Shard

namespace Lens

/-! The strong form is used only before canonicalization. Equal
squared radii exclude dependence of three distinct short words. -/

variable {k l p : ℕ} (s : Lens p) {R : Row p} {x y z : Link}

def circle (l : ℕ) (u : Word) := TwinBase.radius (2*l) (s.split u)
def Strong (R : Row p) (k l : ℕ) (x y : Link) : Prop :=
  s.Match R k l x y ∧ Aligned (2*l) (s.spread x) (s.spread y)
def group (R : Row p) (k l : ℕ) (S : Finset Link) (x : Link) :=
  S.filter (s.Strong R k l x)

lemma dummy (h : Aligned l x y) : Same (0 : Row 1) k l x y :=
  ⟨h,fun _ _ _ => Subsingleton.elim _ _⟩

lemma replace (a : Pulse.Kit) (hs : a.start ≤ l) (ht : l < k)
    (hx : x ∈ a.whole k l) (hy : y ∈ a.whole k l) (he : s.Match R k l x y) :
    s.Match R k l (a.replace k l x) (a.replace k l y) :=
  ⟨(a.replace_same hs ht hx hy (dummy he.1)).1,he.2⟩

lemma free (hu : Short l (s.b*s.b) x.2) (hv : Short l (s.b*s.b) y.2)
    (hw : Short l (s.b*s.b) z.2)
    (hb : s.circle l x.2 = s.circle l y.2) (hc : s.circle l x.2 = s.circle l z.2)
    (hab : x.2 ≠ y.2) (hac : x.2 ≠ z.2) (hbc : y.2 ≠ z.2)
    (hxy : s.Strong R k l x y) (hxz : s.Strong R k l x z) :
    s.Free l x (fun _ : Fin 1 => y) z := by
  have hi : Function.Injective s.split := by
    intro u v he
    funext i
    rw [← s.recover u i,he,s.recover]
  exact TwinBase.fresh (s.half hu) (s.half hv) (s.half hw) hb hc
    (fun h => hab (hi h)) (fun h => hac (hi h)) (fun h => hbc (hi h)) hxy.2 hxz.2
    (by have := s.room; omega)

lemma no_triple (a : Pulse.Kit) (hs : a.start ≤ l) (ht : l < k)
    {Y : Finset Link} (hY : Y ⊆ a.whole k l) (hu : s.Fits k l Y)
    (he : ∀ y ∈ Y, s.circle l x.2 = s.circle l y.2) (hx : x ∈ Y)
    (h : a.replace k l x ∉ s.triples R k l (a.pool k l)) :
    (s.group R k l Y x).card ≤ 2 := by
  have hi (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) (h : s.Match R k l y z)
      (e : y.2 = z.2) : y = z :=
    s.match_inj (hu y hy).1 (hu z hz).1 (hu y hy).2 (hu z hz).2 h
      (fun i hi => Nat.add_right_cancel (by simpa only [e] using h.1 i hi))
  let B := s.group R k l Y x
  have hb : (B.erase x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hxy,hy⟩ := mem_erase.mp hy
    obtain ⟨hxz,hz⟩ := mem_erase.mp hz
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    by_contra hne
    have hf := s.free (hu _ hx).2 (hu _ hy).2 (hu _ hz).2 (he _ hy) (he _ hz)
      (fun hh => hxy.symm (hi _ hx _ hy hy'.1 hh))
      (fun hh => hxz.symm (hi _ hx _ hz hz'.1 hh))
      (fun hh => hne (hi _ hy _ hz (hy'.1.symm.trans hz'.1) hh)) hy' hz'
    have hm := s.replace a hs ht (hY hx) (hY hy) hy'.1
    have hn := s.replace a hs ht (hY hx) (hY hz) hz'.1
    have hh : a.replace k l x ≠ a.replace k l y :=
      fun e => hxy.symm (a.vertical (hY hx) (hY hy) (dummy hy'.1.1) (by have he := congrArg Prod.fst e; exact he))
    exact h (mem_filter.mpr ⟨a.in_pool (hY hx),(a.replace k l y,a.replace k l z),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨a.in_pool (hY hy),hm.1⟩,
      mem_filter.mpr ⟨a.in_pool (hY hz),hn.1⟩⟩,hh,hf⟩,hm,hn⟩)
  have hh : x ∈ B := mem_filter.mpr ⟨hx,Match.refl s _ _ _ _,fun _ _ => rfl⟩
  change B.card ≤ 2
  rw [← card_erase_add_one hh]
  omega

end Lens

end Erdos749.Shard
