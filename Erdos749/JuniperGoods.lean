import Erdos749.JuniperAlphabet

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Distinguish the number of additive pieces from the bit length
of each integer. Multiplication by a smooth integer costs no pieces. -/

def Short (L b n : ℕ) := ∃ U, Spells L b n U

lemma Short.pad (h : Short L b n) (hb : b ≤ c) : Short L c n := by
  obtain ⟨U,hu⟩ := h
  exact ⟨U,hu.pad hb⟩

lemma Short.add (h : Short L b n) (g : Short L c m) : Short L (b+c) (n+m) := by
  obtain ⟨U,hu⟩ := h
  obtain ⟨V,hv⟩ := g
  refine ⟨U++V,by rw [width_append,hu.size,hv.size],
    by rw [List.length_append];exact Nat.add_le_add hu.many hv.many,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with he|he
  · exact hu.good _ he
  · exact hv.good _ he

lemma joined {p q : Rod} (hp : p.bounded L) (hq : q.bounded L) : (p.join q).bounded L := by
  induction p with
  | dot => exact hq
  | node k hk p ih => exact ⟨hp.1,ih hp.2⟩

lemma Short.scale (h : Short L b n) {q : Rod} (hq : q.bounded L) :
    Short L b (n*q.size) := by
  obtain ⟨U,hu⟩ := h
  refine ⟨Cedar.scale U q,by rw [scale_width,hu.size],
    by rw [scale_length];exact hu.many,?_⟩
  intro p hp
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  exact joined (hu.good _ hp') hq

lemma Short.factor (h : Short L b n) (hm : Smooth L m) :
    Short L b (m*n) := by
  obtain ⟨q,hq,hq'⟩ := Rod.of_smooth hm
  rw [mul_comm,←hq]
  exact h.scale hq'

lemma Short.distribute (h : Short L b n) (U : Bars) (hu : ∀ p ∈ U, p.bounded L) :
    Short L (b*U.length) (n*width U) := by
  induction U with
  | nil => simp;exact ⟨[],by constructor <;> simp⟩
  | cons p U ih =>
    rw [width_cons,mul_add,List.length_cons,mul_add,mul_one,add_comm (b*_)]
    exact (h.scale (hu _ (by simp))).add (ih fun q hq => hu q (by simp [hq]))

lemma Short.mul (h : Short L b n) (g : Short L c m) : Short L (b*c) (n*m) := by
  obtain ⟨U,hu⟩ := g
  rw [← hu.size]
  exact (h.distribute U hu.good).pad (Nat.mul_le_mul_left b hu.many)

lemma single (h : Smooth L n) : Short L 1 n := by
  obtain ⟨q,hq,hq'⟩ := Rod.of_smooth h
  exact ⟨[q],by simp [hq],le_rfl,by simpa using hq'⟩

variable {S : Finset ℕ}

def Cards (S : Finset ℕ) (L b m : ℕ) := ∀ n ∈ S, Short L b n ∧ n ≤ 2^m

lemma Cards.pair (h : Cards S L b m) : Cards (Juniper.pair S) L (b+b) (m+1) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  exact ⟨(h x hx).1.add (h y hy).1,by
    rw [pow_succ,mul_two];exact Nat.add_le_add (h x hx).2 (h y hy).2⟩

lemma Cards.square (h : Cards S L b m) : Cards (S*S) L (b*b) (m+m) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  exact ⟨(h x hx).1.mul (h y hy).1,by
    rw [pow_add];exact Nat.mul_le_mul (h x hx).2 (h y hy).2⟩

def toll : ℕ → ℕ
  | 0 => 1
  | k+1 => 8*(toll k * toll k)

lemma inflated (h : Cards S L 1 m) (k) :
    Cards (rise S k) L (toll k) ((m+3)*4^k) := by
  induction k with
  | zero =>
    exact fun x hx => ⟨(h _ hx).1,(h _ hx).2.trans (Nat.pow_le_pow_right (by decide)
      (by rw [pow_zero,mul_one];omega))⟩
  | succ k ih =>
    intro z hz
    obtain ⟨hs,he⟩ := ih.square.pair.pair.pair z hz
    rw [toll,pow_succ]
    exact ⟨hs.pad (by omega),he.trans (Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.one_le_pow k 4 (by decide)]))⟩

end Erdos749.Juniper
