import Erdos749.CedarCrop

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Trial count depends exponentially on window depth but is
independent of the horizon and of the size of the prime. -/

namespace Plan

variable (P : Plan c)

def testbed (T : Shell c) (s : ℕ) (y : Tape p) :=
  (words p T.n).filter fun x => clip 0 (P.pivot T s) x = clip 0 (P.pivot T s) y

def casesFor (T S : Shell c) (s p : ℕ) [Fact p.Prime] : Finset (Context p) :=
  let Z := packets p (P.edge T s) S.n
  Z ×ˢ Z ×ˢ Z

def clash (T S : Shell c) (s : ℕ) (g : ℕ → ZMod p) (B : Finset (Address p)) (m : ℕ) :=
  (P.casesFor T S s p).biUnion fun w =>
    heavy (P.testbed T s w.1) (stock B) (P.Pass T S s g w.2.1 w.2.2) m

lemma test_input (T : Shell c) (s : ℕ) (y : Tape p) :
    P.Input T s (P.testbed T s y) :=
  ⟨filter_subset _ _,fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩

lemma cases_bound (h : Far T S s) (p : ℕ) [Fact p.Prime] :
    (P.casesFor T S s p).card ≤ p^(48*P.stride*P.stride*s) := by
  simp only [casesFor,card_product,packets_card,← pow_add]
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  have hh := P.edge_span h
  rw [mul_assoc 16,mul_assoc 16] at hh
  rw [mul_assoc 48,mul_assoc 48]
  omega

theorem clash_bound (h : Far T S s) (hc : P.Valid g)
    (hT : P.Loaded B T) (hS : P.Loaded B S) (m : ℕ) :
    (P.clash T S s g B m).card * (p^(s/2))^m ≤
      p^(48*P.stride*P.stride*s) * ((stock B).card * (tax c m)^m) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (P.cases_bound h p))
  exact union_bound (fun _ _ => P.moment h hc hT hS (P.test_input _ _ _) _ _ _)

lemma witnesses (h : Far T S s) (hu : P.Input T s X) (hy : y ∈ X)
    (ht : Fixed X (P.demand T S g f t)) :
    X.image (crop (P.edge T s) S.n) ⊆
      (P.testbed T s (crop (P.edge T s) S.n y)).filter fun x =>
        P.Pass T S s g (crop (P.edge T s) S.n t)
          (crop (P.edge T s) S.n (P.dose T S s g t y f)) x f := by
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  have he := hu.same x hx y hy
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨crop_words _ _ (hu.words hx),crop_initial _ _ he⟩,
    P.crop_pass h (P.pass h he (ht x hx y hy))⟩

theorem clear (h : Far T S s) (hf : f ∈ stock B) (hn : f ∉ P.clash T S s g B m)
    (hu : P.Input T s X) (ht : Fixed X (P.demand T S g f t)) : X.card ≤ m := by
  rcases X.eq_empty_or_nonempty with h0|⟨y,hy⟩
  · simp [h0]
  by_contra! hh
  let C := crop (p:=p) (P.edge T s) S.n
  let w : Context p := (C y,C t,C (P.dose T S s g t y f))
  have hw : w ∈ P.casesFor T S s p :=
    mem_product.mpr ⟨crop_in _ _ _,mem_product.mpr ⟨crop_in _ _ _,crop_in _ _ _⟩⟩
  apply hn
  refine mem_biUnion.mpr ⟨w,hw,in_heavy.mpr ⟨hf,?_⟩⟩
  have hb := card_le_card (P.witnesses h hu hy ht)
  rw [card_image_of_injOn (P.crop_inj h hu)] at hb
  exact hh.le.trans hb

def trials := 160*P.stride*P.stride
def cap := P.prefixCap * P.trials

lemma trials_pos : 0 < P.trials := by have := P.stride_pos;unfold trials;positivity

lemma enough (hs : 2 ≤ s) :
    48*P.stride*P.stride*s + (1+s) ≤ s/2*P.trials := by
  have hh := Nat.mul_le_mul_left (P.stride*P.stride) (show s ≤ 3*(s/2) by omega)
  have he := Nat.le_mul_of_pos_left s (Nat.mul_pos P.stride_pos P.stride_pos)
  rw [show P.stride*P.stride*(3*(s/2))=3*(s/2*(P.stride*P.stride)) by ring] at hh
  rw [trials,show s/2*(160*P.stride*P.stride)=160*(s/2*(P.stride*P.stride)) by ring,
    show 48*P.stride*P.stride*s = 48*(P.stride*P.stride*s) by ring]
  omega

end Plan

end Erdos749.Cedar
