import Erdos749.PulsePlan

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

/-! Common interface for canonicalizing a short word. The price of
a mixed collision may depend on both endpoints. -/

structure Kit where
  code : Relay.Frames
  instant : ∀ t, code.time t = t
  g : ℕ
  price : ℕ → ℕ → ℕ
  region : ℕ → ℕ → code.Region
  frozen : ∀ {l k}, code.start ≤ l → l < k →
    ∀ {i}, i ∉ region k l → code.cycles k i ≤ code.load l i
  balance : ∀ {l k}, code.start ≤ l → l < k →
    code.size (region k l) l + code.e*(k-l) + 8*k + (3*k)*(g+1) ≤
      (2*code.e+2)*(k-l) + price k l*g

namespace Kit
variable (a : Kit) {k : ℕ}

abbrev m := a.code.m
abbrev e := a.code.e
abbrev D := 2*a.e+2
abbrev start := a.code.start
abbrev rate := a.code.rate
abbrev L (p : ℕ) := a.start + deadline p a.D
abbrev full (k : ℕ) := a.code.words univ k
abbrev bill (k l : ℕ) := a.code.size (a.region k l) l

lemma supply (hk : a.start ≤ k) : (a.full k).card = 2^(a.rate*k) := by
  rw [full,a.code.words_size hk,a.code.size_all,a.instant]

lemma size_le (k l : ℕ) : a.bill k l ≤ a.e*l := by
  have := a.code.sum_eq (a.region k l) l
  rw [bill,Relay.Frames.size,a.instant]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (by omega)

end Kit

abbrev Plan.kit (a : Plan) : Kit where
  code := a.code
  instant := fun _ => rfl
  g := a.g
  price := fun k _ => a.b*k
  region := a.region
  frozen := fun _ h _ hi => (a.frozen h.le hi).symm.le
  balance := fun hl ht => a.balance hl ht

end Erdos749.Pulse
