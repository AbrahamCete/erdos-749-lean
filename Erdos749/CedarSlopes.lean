import Erdos749.CedarFee

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! One scalar per physical length suffices; neither the prime bound
nor the algebraic price depends on an epoch or horizon. -/

namespace Plan

variable (P : Plan c)

def allowance := c.M*(c.limit+1)*P.cost+1

def Favours (g : ℕ → ZMod p) (n : ℕ) (α : ZMod p) :=
  ∀ (T S : Shell c) s, Far T S s → s ≤ 2*T.n → S.n = n → g T.n ≠ 0 →
    P.Fit T S s (g T.n) α

theorem select (hp : P.allowance < p) (g : ℕ → ZMod p) (n : ℕ) :
    ∃ α, α ≠ 0 ∧ P.Favours g n α := by
  have pick (m) : ∃ Z : Finset (Sky p), Z.card ≤ P.cost ∧ ∀ α : ZMod p, prime p α ∉ Z →
      ∀ (T S : Shell c) s, Far T S s → s ≤ 2*T.n → T.n = m → S.n = n →
      g T.n ≠ 0 → P.Fit T S s (g T.n) α := by
    by_cases h : ∃ (T S : Shell c) (s : ℕ), Far T S s ∧ s ≤ 2*T.n ∧ T.n = m ∧ S.n = n
    · obtain ⟨T,S,s,h,hs,rfl,rfl⟩ := h
      obtain ⟨Z,hZ,hz⟩ := P.fitting h hs (g T.n)
      refine ⟨Z,hZ,?_⟩
      intro α ha T' S' t h' _ ht he hg
      obtain rfl := Shell.inj ht
      obtain rfl := Shell.inj he
      obtain rfl := far_unique h h'
      exact hz _ hg ha
    · exact ⟨∅,by simp,fun _ _ T S s hf hs ht he _ => (h ⟨T,S,s,hf,hs,ht,he⟩).elim⟩
  choose Z hc hz using pick
  let A := insert (0 : Sky p) ((elders c n).biUnion Z)
  have he : A.card ≤ P.allowance :=
    (card_insert_le ..).trans (Nat.add_le_add_right ((card_biUnion_le_card_mul _ _ _
      (fun i _ => hc i)).trans (Nat.mul_le_mul_right _ (elders_size ..))) _)
  have hn : ¬ univ.image (prime p) ⊆ A := by
    intro ht
    have hh := (card_le_card ht).trans he
    rw [card_image_of_injective _ (prime p).injective,card_univ,ZMod.card] at hh
    omega
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  obtain ⟨α,-,rfl⟩ := mem_image.mp hx
  refine ⟨α,fun h => hx' (by simp [A,h]),?_⟩
  intro T S s hf hs ht hg
  exact hz T.n _ (fun h => hx' (mem_insert_of_mem (mem_biUnion.mpr
    ⟨T.n,ht ▸ elder hf hs,h⟩))) T S s hf hs rfl ht hg

def ink (hp : P.allowance < p) (n : ℕ) : ZMod p :=
  (P.select hp (fun j => if _hj : j < n then ink hp j else 0) n).choose
termination_by n

structure Valid (g : ℕ → ZMod p) : Prop where
  nz : ∀ i, g i ≠ 0
  fit : ∀ {T S : Shell c} {s}, Far T S s → s ≤ 2*T.n → P.Fit T S s (g T.n) (g S.n)

theorem valid (hp : P.allowance < p) : P.Valid (P.ink hp) := by
  have he (n : ℕ) : P.ink hp n ≠ 0 ∧
      P.Favours (fun j => if j < n then P.ink hp j else 0) n (P.ink hp n) := by
    have hh : P.ink hp n = (P.select hp (fun j => if j < n then P.ink hp j else 0) n).choose :=
      by rw [ink]
    rw [hh]
    exact (P.select hp _ _).choose_spec
  refine ⟨fun i => (he i).1,?_⟩
  intro T S s hf hs
  simpa only [hf.lt,↓reduceIte] using
    (he S.n).2 T S s hf hs rfl (by simpa only [hf.lt,↓reduceIte] using (he T.n).1)

end Plan

variable {P : Plan c} {g' : ℕ → ZMod p}

lemma Plan.Valid.pricing (h : P.Valid g') (hf : Far T S s) :
    P.Pricing T S (P.pivot T s) (g' T.n) (g' S.n) := by
  by_cases hs : s ≤ 2*T.n
  · exact (h.fit hf hs).head
  · intro l hl
    have ha := (before_iff.mp hl).2
    have hh : P.pivot T s + 3*(P.stride*s) ≤ T.n :=
      Shell.key_high (show 0 < P.pivot T s by omega)
    have := Nat.le_mul_of_pos_left s P.stride_pos
    omega

lemma Plan.Valid.self (h : P.Valid g') (hp : 2 < p) (S : Shell c) :
    P.Pricing S S S.n (g' S.n) (g' S.n) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hh := ZMod.val_natCast_of_lt hp
    intro he
    norm_num at hh
    rw [he,ZMod.val_zero] at hh;omega
  have hh : g' S.n + g' S.n ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 (h.nz _)
  intro l hl
  have he := (before_iff.mp hl).1
  have hw := P.raw_marks (p:=p) he
  have hy := hw.price hw hh
  rw [P.plot_width he] at hy
  exact hy.up (Nat.le_add_right ..)

end Erdos749.Cedar
