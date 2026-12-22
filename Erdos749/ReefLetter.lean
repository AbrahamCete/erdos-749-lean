import Erdos749.ReefHarvest

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Erdos749.Reef.Dial
variable {g : Pattern d n} {X : Bool → Finset F} {x y : ℕ}

lemma low_refines [NeZero R] [NeZero N] (h1 : L ∣ N) {A : Finset (ZMod R)}
    {t : ZMod N} (ht : t ∈ low N A) : sectionAt L t ∈ low L A := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  apply mem_image.mpr
  refine ⟨_,hz,?_⟩
  rw [sectionAt,sectionAt,sectionAt,ZMod.val_natCast]
  exact ((ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq _ _).of_dvd h1)).symm

lemma take_view [NeZero R] (hg : Fine g k) (hm : 0 < m)
    (hR : R = 3^(m*d)-1) (c : Cyclic (m*d) R) (u : ℕ) {Y : Finset F}
    (h : (↑x : ZMod (g.route m u)) ∈ low (g.route m u) (c.part Y)) :
    spin c (g.route m u) x ∈ Y.image (g.snap m u) := by
  obtain ⟨z,hz,he⟩ := mem_image.mp h
  obtain ⟨a,ha,hh,hc⟩ := g.split hg hm u
  rw [← hR] at hh
  have ht := NeZero.pos R
  have hu := Nat.pos_of_dvd_of_pos (show g.route m u ∣ R from ⟨a,hh.symm⟩) ht
  let _ : NeZero (g.route m u) := ⟨hu.ne'⟩
  apply mem_image.mpr
  refine ⟨c.w z,c.letter.mp hz,?_⟩
  rw [Pattern.snap,hc,zpow_natCast,← c.token_val hh,he,Cyclic.token,spin]
  rw [show R/g.route m u = a by rw [←hh,Nat.mul_div_cancel_left _ hu],
      ZMod.val_natCast,mul_comm (x % g.route m u)]
  apply congrArg c.w
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  have hl := (Nat.mod_modEq x (g.route m u)).mul_left' a
  rwa [mul_comm a (g.route m u),hh] at hl

lemma spin_read {c : Cyclic d R} (hR : 0 < R) (he : L*M ∣ R)
    (x : ℕ) :
    spin c (L*M) (L*x) = spin c M x := by
  have : L*M/M=L := Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos
    ((dvd_mul_left M L).trans he) hR)
  have hz := Dial.merge c (dvd_mul_left M L) he x
  rwa [this] at hz

structure Alphabet (g : Pattern d n) (m B : ℕ) (X : Bool → Finset F)
    (c : Cyclic (m*d) R) (b : Bool) (i : Fin n) where
  digits : Finset ℕ
  tag : F
  tag_mem : tag ≠ 0 ∧ tag ∈ cell 3 (m*d)
  valid : Sits (g.radix m i) digits
  cap : Calm (g.radix m i) digits digits B
  square : Rich (g.radix m i) digits (B^2)
  allowed : ∀ x ∈ digits, level m g i (X b) tag (spin c (g.radix m i) x)

lemma rad_div (hg : Fine g k) (hm : 0 < m) (hR : R = 3^(m*d)-1) (i : Fin n) :
    g.radix m i ∣ R := by
  have hh := (g.agenda hg hm).divides (i.val+1) i.isLt
  rw [← hR,g.route_step] at hh
  exact (dvd_mul_left ..).trans hh

lemma rad_gt (hg : Fine g k) (hm : 0 < m) (i : Fin n) : 1 < g.radix m i := by
  have H := (hg.bounds i m hm).1
  rw [← g.radix_cast hg hm] at H
  exact_mod_cast H

theorem alphabet [NeZero R] (hg : Fine g k) (hm : 0 < m) (hR : R = 3^(m*d)-1)
    (c : Cyclic (m*d) R) (f : g.Fused m B X) (b : Bool) (i : Fin n) :
    Nonempty (Alphabet g m B X c b i) := by
  have hl := (g.agenda hg hm).divides i i.isLt.le
  have hn := (g.agenda hg hm).divides (i.val+1) i.isLt
  rw [← hR] at hl hn
  let _ : NeZero (g.route m i) := ⟨(Nat.pos_of_dvd_of_pos hl (NeZero.pos _)).ne'⟩
  let _ : NeZero (g.route m (i.val+1)) :=
    ⟨(Nat.pos_of_dvd_of_pos hn (NeZero.pos _)).ne'⟩
  have hA := f.section_bound hg hm hR c b (u := i.val+1) i.isLt
  have hL := f.section_bound hg hm hR c b (u := i.val) i.isLt.le
  have H := shadow (f.volume_part hR c b) (f.plain hg hm hR c b) hn
  have hl' : g.route m i ∣ g.route m (i.val+1) := ⟨_,g.route_step m i⟩
  obtain ⟨T,_,U,hu,hv,hh,hs⟩ := harvest (g.route_step m i)
    (fun _ hx => low_refines hl' hx) hA H (Coral.ceiling hL)
  refine ⟨U,spin c (g.route m (i.val+1)) T,⟨nz c _ _,home ..⟩,hu,hh,hs,?_⟩
  intro x hx
  refine ⟨nz c _ _,?_,?_⟩
  · rw [← g.radix_cast hg hm,zpow_natCast]
    exact spin_one _ (rad_div hg hm hR i) _
  · have hs' := take_view hg hm hR c (i.val+1) (hv x hx)
    rw [add] at hs'
    have hc : spin c (g.route m (i.val+1)) (g.route m i*x) =
        spin c (g.radix m i) x := by
      rw [g.route_step]
      exact spin_read (NeZero.pos _) (by rwa [← g.route_step]) _
    rwa [hc] at hs'

end Erdos749.Reef
