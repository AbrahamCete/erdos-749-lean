import Erdos749.SquareClass

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

/-! The finite surface (x,y,x²−m y²) has almost uniform upper
convolution, but exactly one representation at twice every vertex.
No estimates of exponential sums are needed. -/

open Erdos749.Packets.Lift

variable {p : ℕ} [Fact p.Prime] {m : ZMod p}

abbrev Point (p : ℕ) := ZMod p × ZMod p

def form (m : ZMod p) (x : Point p) := x.1^2-m*x.2^2

lemma anisotropic (hm : ¬ IsSquare m) (x : Point p) (h : form m x = 0) : x = 0 := by
  by_cases hy : x.2 = 0
  · have hx : x.1 = 0 := by simpa [form,hy] using h
    exact Prod.ext hx hy
  exfalso
  apply hm
  refine ⟨x.1/x.2,?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hy)]
  exact (sub_eq_zero.mp h).symm

def ray : Option (ZMod p) → Point p
  | none => (0,1)
  | some z => (1,z)

lemma spans (x : Point p) (hx : x ≠ 0) :
    ∃ r : Option (ZMod p), ∃ a : ZMod p, a ≠ 0 ∧ x = (a*(ray r).1,a*(ray r).2) := by
  by_cases h : x.1 = 0
  · refine ⟨none,x.2,fun hy => hx (Prod.ext h hy),Prod.ext ?_ ?_⟩ <;> simp [ray,h]
  exact ⟨some (x.2/x.1),x.1,h,Prod.ext (by simp [ray]) (by simp [ray,mul_div_cancel₀ _ h])⟩

def along (m : ZMod p) (x v : Point p) :=
  -(2*(x.1*v.1-m*x.2*v.2))/form m v

def next (m : ZMod p) (x v : Point p) : Point p :=
  x+(along m x v*v.1,along m x v*v.2)

lemma same_form (hm : ¬ IsSquare m) {x y : Point p}
    (h : form m y = form m x) (hxy : y ≠ x) :
    ∃ r : Option (ZMod p), next m x (ray r) = y := by
  obtain ⟨r,a,ha,hr⟩ := spans (y-x) (sub_ne_zero.mpr hxy)
  have he : y = x+(a*(ray r).1,a*(ray r).2) := by rw [← hr,add_sub_cancel]
  have hv : form m (ray r) ≠ 0 := by
    intro hz
    have := anisotropic hm _ hz
    cases r <;> simp [ray] at this
  have hh : a = along m x (ray r) := by
    unfold along
    rw [eq_div_iff hv]
    apply mul_left_cancel₀ ha
    rw [he] at h
    simp only [form,Prod.fst_add,Prod.snd_add] at h ⊢
    linear_combination h
  exact ⟨r,by unfold next; rw [← hh,← he]⟩

def circle (m : ZMod p) (c : ZMod p) := univ.filter (fun x : Point p => form m x = c)

lemma circle_small (hm : ¬ IsSquare m) (c : ZMod p) : (circle m c).card ≤ p+2 := by
  by_cases he : (circle m c).Nonempty
  · obtain ⟨x,hx⟩ := he
    let T := univ.image (fun r : Option (ZMod p) => next m x (ray r))
    have h : circle m c ⊆ insert x T := by
      intro y hy
      by_cases hh : y = x
      · exact mem_insert.mpr (.inl hh)
      obtain ⟨r,hr⟩ := same_form hm ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm) hh
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨r,mem_univ _,hr⟩))
    refine (card_le_card h).trans ((card_insert_le _ _).trans ?_)
    have ht : T.card ≤ p+1 := by
      exact card_image_le.trans (by simp [ZMod.card])
    omega
  rw [not_nonempty_iff_eq_empty.mp he]
  simp

def patch (m : ZMod p) (u : Point p) (w : ZMod p) :=
  univ.filter (fun x : Point p => form m x + form m (u-x) = w)

lemma patch_id (m : ZMod p) (u x : Point p) :
    form m (2*x-u) = 2*(form m x + form m (u-x))-form m u := by
  simp only [form,Prod.fst_sub,Prod.snd_sub,Prod.fst_mul,Prod.snd_mul]
  change ((2:ZMod p)*x.1-u.1)^2 - m*((2:ZMod p)*x.2-u.2)^2 = _
  ring

lemma patch_small (hp : 7 < p) (hm : ¬ IsSquare m) (u : Point p) (w : ZMod p) :
    (patch m u w).card ≤ p+2 := by
  refine le_trans (card_le_card_of_injOn (fun x : Point p => 2*x-u)
    ?_ ?_) (circle_small hm (2*w-form m u))
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [patch_id,(mem_filter.mp hx).2]⟩
  intro x _ y _ h
  have he := sub_left_inj.mp h
  exact Prod.ext (mul_left_cancel₀ (two_nz hp) (congrArg Prod.fst he))
    (mul_left_cancel₀ (two_nz hp) (congrArg Prod.snd he))

lemma double_small (hp : 7 < p) (hm : ¬ IsSquare m) (a : Point p) :
    (patch m (2*a) (2*form m a)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  have one (x : Point p) (hx : x ∈ patch m (2*a) (2*form m a)) : x = a := by
    have he : form m (2*x-2*a) = 0 := by
      rw [patch_id,(mem_filter.mp hx).2]
      simp only [form,Prod.fst_mul,Prod.snd_mul]
      change 2*(2*(a.1^2-m*a.2^2))-(((2:ZMod p)*a.1)^2-m*((2:ZMod p)*a.2)^2)=0
      ring
    have ht := sub_eq_zero.mp (anisotropic hm _ he)
    exact Prod.ext (mul_left_cancel₀ (two_nz hp) (congrArg Prod.fst ht))
      (mul_left_cancel₀ (two_nz hp) (congrArg Prod.snd ht))
  exact fun x hx y hy => (one x hx).trans (one y hy).symm

end Erdos749.Moment.Prism
