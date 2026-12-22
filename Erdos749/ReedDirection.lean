import Erdos749.ReedDock

/-!
Large intersections force short rational slopes. We do not need to
normalize a rational function: take two possibly different short
differences by pigeonhole, then cross multiply.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {K : Type*} [Field K] {h w k : ℕ} (H : Place K h)
variable {p q : Word} {x y u v : K}

theorem mem_box_ne (hp : p ≠ 0) : p ∈ box w ↔ p.natDegree < w := by
  rw [mem_box, natDegree_lt_iff_degree_lt hp]

theorem times_box (hp : p ∈ box w) (hq : q ∈ box w) (hh : w+w ≤ h) :
    p*q ∈ box h := by
  by_cases a : p = 0
  · simp [a]
  by_cases b : q = 0
  · simp [b]
  rw [mem_box_ne (mul_ne_zero a b), natDegree_mul a b]
  exact (add_lt_add ((mem_box_ne a).mp hp) ((mem_box_ne b).mp hq)).trans_le hh

/-- The first k high coefficients of a w-bit polynomial. -/
def top (w k : ℕ) (p : Word) (i : Fin k) := p.coeff (w-k+i.val)

theorem top_sub (hp : p ∈ box w) (hq : q ∈ box w) (ht : top w k p = top w k q) :
    p - q ∈ box (w-k) := by
  rw [mem_box, degree_lt_iff_coeff_zero]
  intro n hn
  by_cases h : n < w
  · rw [coeff_sub, sub_eq_zero]
    let i : Fin k := ⟨n-(w-k),by omega⟩
    have H := congrFun ht i
    unfold top at H
    simpa [i, Nat.add_sub_of_le hn] using H
  · exact (degree_lt_iff_coeff_zero _ _).mp (mem_box.mp (sub_mem_box hp hq)) n (by omega)

def ratios (H : Place K h) (w : ℕ) :=
  ((box w) ×ˢ (box w)).image fun p => H.read p.1 / H.read p.2

theorem card_ratios (w : ℕ) : #(ratios H w) ≤ 2 ^ (w+w) := by
  refine card_image_le.trans ?_
  rw [card_product, card_box, pow_add]

lemma Place.nonzero (hw : w ≤ h) (hp : p ∈ box w) (hn : p ≠ 0) : H.read p ≠ 0 :=
  fun hz => hn (H.short (box_mono hw hp) (zero_mem_box h) (hz.trans (map_zero H.read).symm))

theorem shorten (hh : w+w ≤ h) {a b c d : Word} (ha : a ∈ box (w-k))
    (hb : b ∈ box w) (hc : c ∈ box w) (hd : d ∈ box (w-k))
    (ha' : a ≠ 0) (hb' : b ≠ 0) (hc' : c ≠ 0) (hd' : d ≠ 0)
    (hz : H.read a / H.read b = x) (hz' : H.read c / H.read d = x) :
    x ∈ ratios H (w-k) := by
  by_cases he : b ∈ box (w-k)
  · exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha, he⟩, hz⟩
  have hw : w ≤ h := by omega
  have h₁ := box_mono (Nat.sub_le w k) ha
  have h₂ := box_mono (Nat.sub_le w k) hd
  have hl := (div_eq_div_iff (H.nonzero hw hb hb') (H.nonzero hw h₂ hd')).mp
    (hz.trans hz'.symm)
  rw [← map_mul, ← map_mul] at hl
  have hid := H.short (times_box h₁ h₂ hh) (times_box hc hb hh) hl
  have hg := congrArg natDegree hid
  rw [natDegree_mul ha' hd', natDegree_mul hc' hb'] at hg
  rw [mem_box_ne ha'] at ha
  rw [mem_box_ne hd'] at hd
  rw [mem_box_ne hb'] at he
  have hcs : c ∈ box (w-k) := (mem_box_ne hc').mpr (by omega)
  exact mem_image.mpr ⟨(c,d), mem_product.mpr ⟨hcs,(mem_box_ne hd').mpr hd⟩, hz'⟩

lemma close_points {s : Finset K} (hs : 2 ^ k < #s) (ha : s ⊆ flat H w x u) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ c ∈ box (w-k), u * H.read c = i-j := by
  have hsol : ∀ i : s, ∃ c ∈ box w, x + u * H.read c = i.val :=
    fun i => (mem_flat H).mp (ha i.property)
  choose c hc he using hsol
  have hcard : #(univ : Finset (Fin k → Bit)) < #(univ : Finset s) := by
    simpa [Bit, ZMod.card] using hs
  obtain ⟨i,_,j,_,hne,ht⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f:=fun i => top w k (c i)) (fun _ _ => mem_univ _)
  refine ⟨i,i.property,j,j.property,fun hij => hne (Subtype.ext hij),
    c i-c j,top_sub (hc i) (hc j) ht,?_⟩
  rw [map_sub, mul_sub, ← he i, ← he j, add_sub_add_left_eq_sub]

lemma diff_points (ha : x ∈ flat H w y v) (hb : u ∈ flat H w y v) :
    ∃ b ∈ box w, v * H.read b = x-u := by
  obtain ⟨p,hp,rfl⟩ := (mem_flat H).mp ha
  obtain ⟨q,hq,rfl⟩ := (mem_flat H).mp hb
  exact ⟨p-q,sub_mem_box hp hq,by rw [map_sub, mul_sub, add_sub_add_left_eq_sub]⟩

lemma quotient {c d : Word} {z : K} (hz : z ≠ 0)
    (hc : u * H.read c = z) (hd : v * H.read d = z) :
    c ≠ 0 ∧ d ≠ 0 ∧ H.read c / H.read d = v / u := by
  have h₁ : u * H.read c ≠ 0 := hc.symm ▸ hz
  have h₂ : v * H.read d ≠ 0 := hd.symm ▸ hz
  refine ⟨fun h => h₁ (by simp [h]), fun h => h₂ (by simp [h]), ?_⟩
  apply (div_eq_div_iff (right_ne_zero_of_mul h₂) (left_ne_zero_of_mul h₁)).mpr
  rw [mul_comm _ u, hc, hd]

theorem direction (hh : w+w ≤ h) (hp : v / u ∉ ratios H (w-k)) (x y : K) :
    #(flat H w x u ∩ flat H w y v) ≤ 2 ^ k := by
  by_contra! hbig
  obtain ⟨i,hi,j,hj,hij,a,ha,ha'⟩ := close_points H hbig inter_subset_left
  obtain ⟨b,hb,hb'⟩ := diff_points H (mem_inter.mp hi).2 (mem_inter.mp hj).2
  obtain ⟨an,bn,hab⟩ := quotient H (sub_ne_zero.mpr hij) ha' hb'
  obtain ⟨m,hm,n,hn,hmn,d,hd,hd'⟩ := close_points H hbig inter_subset_right
  obtain ⟨c,hc,hc'⟩ := diff_points H (mem_inter.mp hm).1 (mem_inter.mp hn).1
  obtain ⟨cn,dn,hcd⟩ := quotient H (sub_ne_zero.mpr hmn) hc' hd'
  exact hp (shorten H hh ha hb hc hd an bn cn dn hab hcd)

end Erdos749.Reed
