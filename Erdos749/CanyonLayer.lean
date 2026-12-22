import Erdos749.CanyonCoverage

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

variable {V W : Type} [NeZero P] [NeZero R] {C J : ℕ}

def joinPatch (X : V → Finset (ZMod P)) (U : W → Finset (ZMod R))
    (v : V × W × (ZMod P → ZMod R)) := wheel (X v.1) (U v.2.1) v.2.2

lemma multiply {X : V → Finset (ZMod P)} {x : Bool → V → Finset (ZMod P)}
    {U : W → Finset (ZMod R)} {y : Bool → W → Finset (ZMod R)}
    (h : Beacon.Mark X x P C J) (g : Beacon.Mark U y R B K) :
    Beacon.Mark (joinPatch X U) (fun b => joinPatch (x b) (y b)) (P*R) (C*B) (J*K) where
  cover v w := reach (h.cover v.1 w.1) (g.cover v.2.1 w.2.1) v.2.2 w.2.2
  cap v w := joins (h.cap v.1 w.1) (g.cap v.2.1 w.2.1) v.2.2 w.2.2
  inside e v := wheel_sub (h.inside e v.1) (g.inside e v.2.1) _
  mass e v := by
    rw [joinPatch,wheel_size,mul_pow]
    exact (Nat.mul_le_mul (h.mass e v.1) (g.mass e v.2.1)).trans_eq (by ring)
  opposite v w := joins (h.opposite v.1 w.1) (g.opposite v.2.1 w.2.1) v.2.2 w.2.2

structure Stock (P C J d n : ℕ) where
  F : Roll Unit P C d d
  g : Bool → F.Code → Finset (ZMod P)
  marked : Beacon.Mark (fun v => F.patch v ()) g P (C^n) (J^n)
  total : F.width = n*d
  exact_turns : F.turns = n
  exact_lost : F.lost = 0

def first (C J d : ℕ) : Stock 1 C J d 0 where
  F := newRoll Unit C d d
  g := fun _ _ => {0}
  marked := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact fun _ _ _ => ⟨0,mem_singleton_self _,0,mem_singleton_self _,Subsingleton.elim _ _⟩
    · exact fun _ _ _ => card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
    · exact fun _ _ => Subset.rfl
    · simp
    · exact fun _ _ _ => card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
  total := (Nat.zero_mul d).symm
  exact_turns := rfl
  exact_lost := rfl

def Stock.push (S : Stock P C J d n) (hw : Window C d d)
    {Y : Finset (ZMod R)} {y : Bool → Finset (ZMod R)}
    (h : Beacon.Mark (fun _ : Unit => Y) (fun b _ => y b) R C J)
    (hl : 16^d ≤ R) (hs : Y.card ≤ C*4^d) : Stock (P*R) C J d (n+1) where
  F := S.F.next hw (fun _ => Y) le_rfl le_rfl hl (fun _ => hs)
    (fun _ _ => C) (fun _ _ => h.cap () ())
  g := fun b v => wheel (S.g b v.1) (y b) v.2
  marked := by
    rw [pow_succ,pow_succ J]
    have hh := multiply S.marked h
    let j (v : S.F.Code × (ZMod P → ZMod R)) := (v.1,(),v.2)
    exact ⟨fun v w => hh.cover (j v) (j w),fun v w => hh.cap (j v) (j w),
      fun e v => hh.inside e (j v),fun e v => hh.mass e (j v),
      fun v w => hh.opposite (j v) (j w)⟩
  total := by change S.F.width+d = _;rw [S.total,Nat.succ_mul]
  exact_turns := by change S.F.turns+1 = _;rw [S.exact_turns]
  exact_lost := S.exact_lost

end Erdos749.Canyon
