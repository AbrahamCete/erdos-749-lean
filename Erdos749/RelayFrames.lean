import Erdos749.RelayCost

open Finset Real AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

/-! The shared raw-label interface. The old lagged equal-start relay
and the staggered, untagged pulse use exactly the same prime code. -/

def makeClock (e : ℕ) (he : 16384 ≤ e) : Clock where
  h := 2*e+2
  e := e
  room := by omega
  many := by omega

structure Frames where
  m : ℕ
  load : ℕ → Fin m → ℕ
  lamp : ℕ → Fin m
  mono : ∀ {u v}, u ≤ v → ∀ i, load u i ≤ load v i
  total : ∀ t, ∑ i, load t i = t
  at_row : ∀ {t i j}, j < load t i → ∃ r < t, lamp r = i ∧ load r i = j
  time : ℕ → ℕ
  early : ∀ t, time t ≤ t
  ordered : ∀ {l k}, l ≤ k → time l ≤ time k
  pace : ∀ {l k}, l ≤ k → time k - time l ≤ k-l
  e : ℕ
  e_large : 16384 ≤ e
  start : ℕ
  ready : ∀ {k}, start ≤ k → ∀ i, (makeClock e e_large).start ≤ load (time k) i ∧
    k < 2^(load (time k) i)

namespace Frames
variable (a : Frames)

abbrev Region := Finset (Fin a.m)
def clock := makeClock a.e a.e_large
def h := 2*a.e+2
def rate := a.e-3
def cycles (k) := a.load (a.time k)
def weight (s : a.Region) (k) := ∑ i ∈ s, a.load k i
def size (s : a.Region) (k) := a.rate * a.weight s (a.time k)

lemma cycles_ready {k} (hk : a.start ≤ k) (i) :
    a.clock.start ≤ a.cycles k i ∧ k < 2^(a.cycles k i) := a.ready hk i

lemma sum_eq (s : a.Region) (k) : a.weight s k + a.weight sᶜ k = k := by
  rw [weight,weight,sum_add_sum_compl,a.total]

end Frames

abbrev Plan.core (a : Plan) : Frames where
  m := a.m
  load := a.load
  lamp := a.lamp
  mono := a.mono
  total := a.total
  at_row := a.at_row
  time := a.time
  early := a.early
  ordered := a.ordered
  pace := a.pace
  e := a.e
  e_large := a.e_large
  start := a.start
  ready := a.cycles_ready

end Erdos749.Relay
