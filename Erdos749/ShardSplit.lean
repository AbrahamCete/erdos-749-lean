import Erdos749.TwinBaseTriple

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Shard

/-! Split each raw digit into two half digits. The leading physical
term separates *sums* of half digits. High test rows may address the
two halves independently, without paying for two field outputs. -/

structure Lens (p : ℕ) where
  b : ℕ
  pos : 0 < b
  room : 4*(b*b) ≤ p

namespace Lens
variable {k l p : ℕ} (a : Lens p) {u v : Word} {x y : Link}

def split (u : Word) (j : ℕ) :=
  if j%2 = 0 then u (j/2) % a.b else u (j/2) / a.b

def spread (x : Link) : Link := (a.split x.1, a.split x.2)
def lead (u : Word) (i : ℕ) := u i % a.b + 2*a.b*(u i / a.b)

lemma even (u : Word) (i) : a.split u (2*i) = u i % a.b := by
  simp [split]
lemma odd (u : Word) (i) : a.split u (2*i+1) = u i / a.b := by
  simp only [split,show (2*i+1)%2 ≠ 0 by omega,ite_false,show (2*i+1)/2=i by omega]

lemma half (hu : Short k (a.b*a.b) u) : Short (2*k) a.b (a.split u) := by
  constructor
  · intro j hj
    unfold split
    split
    · exact Nat.mod_lt _ a.pos
    · exact (Nat.div_lt_iff_lt_mul a.pos).mpr (hu.1 _ (by omega))
  · intro j hj
    simp [split,hu.2 (j/2) (by omega)]

lemma recover (u : Word) (i : ℕ) :
    a.split u (2*i) + a.b*a.split u (2*i+1) = u i := by
  rw [even,odd,Nat.mod_add_div]

lemma together (he : Aligned (2*l) (a.spread x) (a.spread y)) : Aligned l x y := by
  intro i hi
  have h₀ := he (2*i) (by omega)
  have h₁ := he (2*i+1) (by omega)
  simp only [spread] at h₀ h₁
  have hh (w : Link) : w.1 i + w.2 i =
      (a.split w.1 (2*i)+a.split w.2 (2*i)) +
        a.b*(a.split w.1 (2*i+1)+a.split w.2 (2*i+1)) := by
    symm
    linear_combination a.recover w.1 i + a.recover w.2 i
  rw [hh x,hh y,h₀,h₁]

lemma lead_eq (u : Word) (i) : a.lead u i = u i + a.b*(u i / a.b) := by
  unfold lead
  have hh := Nat.mod_add_div (u i) a.b
  nlinarith

lemma small (hu : Short k (a.b*a.b) u) {i : ℕ} (hi : i < k) :
    a.lead u i < 2*(a.b*a.b) := by
  rw [lead_eq]
  have := Nat.mod_add_div (u i) a.b
  have := hu.1 _ hi
  omega

lemma sum_inj {i : ℕ} (h : a.lead x.1 i + a.lead x.2 i = a.lead y.1 i + a.lead y.2 i) :
    ∀ j, j/2 = i → (a.spread x).1 j + (a.spread x).2 j =
      (a.spread y).1 j + (a.spread y).2 j := by
  let L (w : Link) := w.1 i % a.b + w.2 i % a.b
  let H (w : Link) := w.1 i / a.b + w.2 i / a.b
  have hl (w : Link) : L w < 2*a.b := by
    exact (add_lt_add (Nat.mod_lt _ a.pos) (Nat.mod_lt _ a.pos)).trans_le (by omega)
  have he : L x + 2*a.b*H x = L y + 2*a.b*H y := by
    unfold lead at h
    unfold L H
    linear_combination h
  have hh := congrArg (· % (2*a.b)) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hl _)] at hh
  have hv : H x = H y := by
    rw [hh] at he
    exact Nat.eq_of_mul_eq_mul_left (by have := a.pos; omega : 0 < 2*a.b) (add_left_cancel he)
  intro j hj
  simp only [spread,split,hj]
  split <;> assumption

lemma lead_inj {i : ℕ} (h : a.lead u i = a.lead v i) : u i = v i := by
  have he := a.sum_inj (x := (u,u)) (y := (v,v)) (congrArg (fun t => t+t) h)
  have h₀ := he (2*i) (by omega)
  have h₁ := he (2*i+1) (by omega)
  simp only [spread] at h₀ h₁
  have h₂ : a.split u (2*i) = a.split v (2*i) := by omega
  have h₃ : a.split u (2*i+1) = a.split v (2*i+1) := by omega
  exact (a.recover u i).symm.trans (by rw [h₂,h₃,a.recover])

end Lens

end Erdos749.Shard
