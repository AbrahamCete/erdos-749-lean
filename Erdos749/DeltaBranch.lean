import Erdos749.DeltaDrift

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Every triangular stack of the complementary arms has a
single compatible branch accumulating at least the sum of the
one-place excesses. The translations need not be periodic in
depth or shared between the arms. -/

variable [NeZero M] {D E : Finset (ZMod M)}

def Level (E D : Finset (ZMod M)) (g f : Orient M) (d : ℕ) (z : ZMod (M^d)) :=
  mixed (stack E g d) (stack D f d) z

lemma raise_peak (h : Covers E D) (hm : ∃ t, k+1 ≤ mixed E D t) (f g : Orient M) (d : ℕ)
    (z : ZMod (M^d)) (hz : 1 ≤ Level E D g f d z) :
    ∃ t : ZMod (M^(d+1)), low (M^d) M t = z ∧
      Level E D g f d z + k ≤ Level E D g f (d+1) t := by
  obtain ⟨u,hu⟩ := hm
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (meet (stack E g d) (stack D f d) z).card from hz)
  exact advance (U := fun x => slides E (g d x)) (V := fun x => slides D (f d x))
    hx (hu.trans (slide_count E D _ _ u)) (fun _ _ _ _ => slides_cover h _ _)

omit [NeZero M] in
lemma ground (D E : Finset (ZMod M)) (f g : Orient M) :
    1 ≤ Level E D g f 0 0 := by
  unfold Level mixed
  exact Nat.succ_le_of_lt (card_pos.mpr (by
    rw [stack,stack]
    exact ⟨0,mem_meet.mpr ⟨mem_singleton_self _,by rw [sub_self]; exact mem_singleton_self _⟩⟩))

theorem branch (h : Covers E D) (hm : ∃ t, k+1 ≤ mixed E D t) (f g : Orient M) :
    ∃ z : ∀ d : ℕ, ZMod (M^d), ∀ d,
      low (M^d) M (z (d+1)) = z d ∧
      Level E D g f d (z d) + k ≤ Level E D g f (d+1) (z (d+1)) ∧
      1+d*k ≤ Level E D g f d (z d) := by
  let R (d : ℕ) := {z : ZMod (M^d) // 1+d*k ≤ Level E D g f d z}
  have hh (d : ℕ) (z : R d) : ∃ t : R (d+1), low (M^d) M t.val = z.val ∧
      Level E D g f d z.val+k ≤ Level E D g f (d+1) t.val := by
    obtain ⟨t,ht,hu⟩ := raise_peak h hm f g d z.val (by have := z.property; omega)
    exact ⟨⟨t,by rw [add_mul,one_mul]; have := z.property; omega⟩,ht,hu⟩
  choose step hs using hh
  let z : ∀ d, R d := Nat.rec (motive := R)
    ⟨0,by rw [Nat.zero_mul,add_zero]; exact ground D E f g⟩ step
  exact ⟨fun d => (z d).val,fun d => ⟨(hs d (z d)).1,(hs d (z d)).2,(z d).property⟩⟩

theorem drift (F : Frame p n) (W : Wheel p n) (hn : 3 ≤ n)
    (f g : Orient (period p n)) :
    ∃ z : ∀ d : ℕ, ZMod (period p n ^ d), ∀ d,
      low (period p n ^ d) (period p n) (z (d+1)) = z d ∧
      1+d*(p^2+p) ≤ mixed (stack (screen F W) g d) (stack (ruler F W) f d) (z d) := by
  obtain ⟨u,hu⟩ := crest F W hn
  obtain ⟨z,hz⟩ := branch (cover F W) ⟨u,hu.ge⟩ f g
  exact ⟨z,fun d => ⟨(hz d).1,(hz d).2.2⟩⟩

end Erdos749.Delta
