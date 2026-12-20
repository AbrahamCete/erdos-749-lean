import Erdos749.DuetSpan

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

namespace Cycle
variable (a : Cycle 2) {t u v i j : ℕ}

/-! The three colours of a word: whole word, current clock, and
current plus next clock. At each shell they have the same total length.
Only an interval-dependent selection of them pays for a mixed fibre. -/

def width := 3*a.d+16
def tip (t : ℕ) := a.B*a.spent t
def lead (t : ℕ) := a.width*t-3*a.tip t
def upper (v u : ℕ) :=
  if a.burst v = a.burst u then a.width*v else a.lead v
def lower (v u : ℕ) :=
  if a.burst v = a.burst u then a.tip u
  else if a.burst v = a.burst u+1 then 2*a.tip u else 0
def fare (v u : ℕ) := a.upper v u + a.lower v u

lemma quota (ht : a.total ≤ t) : a.lead t + 3*a.tip t = a.width*t := by
  have hh : a.tip t ≤ a.d*t := a.progress ht
  rw [lead,Nat.sub_add_cancel]
  unfold width
  rw [add_mul,mul_assoc]
  omega

lemma traffic (h : u ≤ v) (hu : a.total ≤ u) :
    3*a.B*(∑ i ∈ a.region v u, a.level u i) + 16*v ≤ 3*a.B*(v-u) + a.fare v u := by
  have hh := Nat.mul_le_mul_left (3*a.B) (a.load_bound h hu)
  have he := congrArg (3*a.B * ·) (a.elapsed h hu)
  have hp := (a.paced (a.burst v)).trans (Nat.mul_le_mul_left _ (a.left (hu.trans h)))
  have ht := Nat.mul_le_mul_left a.B (a.budget hu)
  have hr := (a.progress hu).trans (Nat.mul_le_mul_left _ h)
  have hm := a.before h
  have hq := a.quota (hu.trans h)
  have hx := congrArg (3*a.B * ·) (Nat.sub_add_cancel h)
  unfold tip width at hq
  unfold fare upper lower
  split_ifs with h₁ h₂
  · have hs : a.work u v = 0 := by simp [work,h₁]
    rw [hs] at hh
    unfold width tip
    linarith only [hh,hp,hr,hx,Nat.mul_le_mul_left (3*a.B) h]
  · have hw := Nat.mul_le_mul_left a.B (a.shift1 h₂.ge)
    unfold tip
    linarith only [hh,he,hp,ht,hr,hq,hw,hx]
  · have hw := Nat.mul_le_mul_left a.B (a.shift2 (show a.burst u+2 ≤ a.burst v by omega))
    linarith only [hh,he,hp,ht,hr,hq,hw,hx]

end Cycle

end Erdos749.Duet
