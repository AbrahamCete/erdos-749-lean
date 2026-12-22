import Erdos749.CedarPencil

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! Serial pricing of a concatenation. The individual check sums
are known, so the per-piece costs multiply without any independence. -/

lemma project {A B C : Type} [DecidableEq B] [DecidableEq C] {W : Finset A} {f : A → B} {g : A → C}
    (h : ∀ x ∈ W, ∀ y ∈ W, f x = f y → g x = g y) :
    (W.image g).card ≤ (W.image f).card := by
  rcases W.eq_empty_or_nonempty with hw|⟨w,hw⟩
  · simp [hw]
  let r (i : C) := if hi : i ∈ W.image g then (mem_image.mp hi).choose else w
  have hr {i} (hi : i ∈ W.image g) : r i ∈ W ∧ g (r i) = i := by
    rw [show r i = _ from dite_eq_left hi]
    exact (mem_image.mp hi).choose_spec
  apply card_le_card_of_injOn (f ∘ r)
  · intro i hi; exact mem_image_of_mem f (hr hi).1
  · intro i hi j hj he
    exact (hr hi).2.symm.trans ((h _ (hr hi).1 _ (hr hj).1 he).trans (hr hj).2)

lemma dual {A B C E : Type} [DecidableEq B] [DecidableEq C] [DecidableEq E] {W : Finset A} {f : A → B} {g : A → C} {h : A → E}
    (hf : (W.image f).card ≤ b) (hg : (W.image g).card ≤ d)
    (he : ∀ x ∈ W, ∀ y ∈ W, f x = f y → g x = g y → h x = h y) :
    (W.image h).card ≤ b*d := by
  have hh : W.image (fun x => (f x,g x)) ⊆ W.image f ×ˢ W.image g := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  refine (project (f:=fun x => (f x,g x)) ?_).trans ((card_le_card hh).trans ?_)
  · intro x hx y hy hxy
    exact he x hx y hy (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  · rw [card_product]
    exact Nat.mul_le_mul hf hg

lemma two {A B : Type} [DecidableEq B] {W : Finset A} {f : A → B}
    (h : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, f x ≠ f y → f x ≠ f z → f y = f z) :
    (W.image f).card ≤ 2 := by
  by_cases he : Fixed W f
  · exact he.one.trans (by decide)
  unfold Fixed at he; push Not at he
  obtain ⟨x,hx,y,hy,hxy⟩ := he
  apply (card_le_card _).trans (card_le_two (a:=f x) (b:=f y))
  intro d hd
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  by_cases hh : f x = f z
  · simp [hh]
  · simp [h x hx y hy z hz hxy hh]

variable {A B : Tape p → Tape p} {t' : Tape p}

def Price (A B : Tape p → Tape p) (α β : ZMod p) (a n k : ℕ) :=
  ∀ (t : Tape p) W, Fixed W (clip a n ∘ signal A B α β t) →
    (W.image (clip a n)).card ≤ 2^k

lemma Price.add (h : Price A B α β a m i) (h' : Price A B α β (a+m) n j) :
    Price A B α β a (m+n) (i+j) := by
  intro t W ht
  have h1 : Fixed W (clip a m ∘ signal A B α β t) :=
    fun x hx y hy => clip_eq.mpr fun k hk => clip_eq.mp (ht x hx y hy) k (by omega)
  have h2 : Fixed W (clip (a+m) n ∘ signal A B α β t) := by
    intro x hx y hy
    refine clip_eq.mpr fun k hk => ?_
    rw [add_assoc]
    exact clip_eq.mp (ht x hx y hy) _ (by omega)
  rw [pow_add]
  apply dual (h t W h1) (h' t W h2)
  intro x _ y _ he he'
  apply clip_eq.mpr
  intro k hk
  rcases lt_or_ge k m with hh|hh
  · exact clip_eq.mp he k hh
  · simpa only [add_assoc,Nat.add_sub_of_le hh] using clip_eq.mp he' (k-m) (by omega)

lemma Price.up (h : Price A B α β a m i) (hij : i ≤ j) :
    Price A B α β a m j :=
  fun t W ht => (h t W ht).trans (Nat.pow_le_pow_right (by decide) hij)

lemma weighted {K : Type} [Field K] {α β t x y : K}
    (he : α*x^2 + β*(t-x)^2 = α*y^2 + β*(t-y)^2) (h : x ≠ y) :
    (α+β)*(x+y)=2*β*t := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr h)
  linear_combination he

lemma Chart.two (h : Chart A a q) (h' : Chart B a q) (hne : α+β ≠ 0) :
    Price A B α β a q.size 1 := by
  intro t W ht
  let v (x : Tape p) := scan q (clip a q.size x)
  have he (x : Tape p) :
      v (signal A B α β t x) = prime p α*(v x)^2 + prime p β*(v t-v x)^2 := by
    simp only [v,signal,clip_add,clip_smul,h x,h' (t-x),scan_add,scan_smul,parabola_read,
      clip_sub,scan_sub]
  have hi {x y : Tape p} (hw : v x = v y) : clip a q.size x = clip a q.size y :=
    scan_inj q (clip_mem ..) (clip_mem ..) hw
  have hj (x) (hx : x ∈ W) (y) (hy : y ∈ W) (hh : clip a q.size x ≠ clip a q.size y) :
      (prime p α+prime p β)*(v x+v y)=2*prime p β*v t := by
    apply weighted _ (fun h => hh (hi h))
    rw [← he,← he]
    exact congrArg (scan q) (ht x hx y hy)
  have hh : prime p α+prime p β ≠ 0 := by rw [← map_add]; exact (map_ne_zero _).mpr hne
  rw [pow_one]
  apply Cedar.two
  intro x hx y hy z hz hy' hz'
  exact hi (add_left_cancel (mul_left_cancel₀ hh
    ((hj x hx y hy hy').trans (hj x hx z hz hz').symm)))

lemma Marks.price (h : Marks A a U) (h' : Marks B a U) (hne : α+β ≠ 0) :
    Price A B α β a (width U) U.length := by
  induction U generalizing a with
  | nil =>
    intro t W _
    simpa using Fixed.one (T:=W) (f:=clip a 0) (by intro x _ y _;simp [clip_eq])
  | cons q U ih =>
    rw [width_cons,List.length_cons,add_comm U.length]
    exact (h.1.two h'.1 hne).add (ih h.2 h'.2)

end Erdos749.Cedar
