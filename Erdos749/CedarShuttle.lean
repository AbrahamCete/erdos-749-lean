import Erdos749.CedarTensor

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! During a seam sweep the active tape can use the whole scratch
allowance: the inactive one is always in a compressed state. -/

variable {U V : Bars} {B S : ℕ} {p q : Rod}

lemma lean_weave {F G : ℕ → Bars} (hF : CompactReel L a b t U F) (hG : CompactReel L a b t V G)
    (hs : a ≤ b) (hu : width U = n) (hv : width V = n) :
    Route L (b+a) (n*(2*t)) U V.reverse := by
  let Z (j : ℕ) := (G (n-j)).reverse ++ F j
  have hh (i : ℕ) (hi : i < n) :
      Route L (b+a) (2*t) (Z i) (Z (i+1)) := by
    have hu' := ((hF.unwind i (by omega)).book (G (n-i)).reverse []).pad
      (b:=b+a) (by simp; have := hG.many (n-i); omega) le_rfl
    have hv' := ((hG.unwind (n-(i+1)) (by omega)).back.turn.book [] (F (i+1))).pad
      (b:=b+a) (by simp; exact hF.many _) le_rfl
    rw [two_mul]
    unfold Z
    simp only [List.append_nil] at hu'
    simp only [List.reverse_cons,List.nil_append,List.append_assoc,List.singleton_append,
      show n-(i+1)+1 = n-i by omega] at hv'
    exact hu'.chain hv'
  have he (j) (hj : j ≤ n) : Route L (b+a) (j*(2*t)) (Z 0) (Z j) := by
    induction j with
    | zero =>
      apply Route.idle
      simpa [Z] using Nat.add_le_add ((hG.many n).trans hs) (hF.many 0)
    | succ j ih =>
      rw [add_mul,one_mul]
      exact (ih (by omega)).chain (hh j hj)
  have he' := he n le_rfl
  have hf := hF.stop
  have hg := hG.stop
  rw [hu] at hf
  rw [hv] at hg
  simpa [Z,hG.start,hF.start,hf,hg] using he'


def Switch (L B H K S t : ℕ) :=
  ∀ {U V : Bars} {n : ℕ}, Spells L (B+1) n U → Spells L (B+1) n V →
    n ≤ 2^H → n ≤ K → Route L S t U V

lemma Switch.run (C : Code L H B) (hs : Switch L B H M S t) (hp : p.bounded L)
    (hx : p.size ≤ 2^H) (hy : p.size ≤ M) :
    Run L B S t [p] := by
  let F (i : ℕ) := if i = 0 then [p] else C.pay (p.size-i)
  have he (i : ℕ) : Spells L B (p.size-i) (F i) := by
    unfold F; split
    · rename_i hi; subst i
      exact ⟨by simp,C.one,fun _ h => List.mem_singleton.mp h ▸ hp⟩
    · exact C.spell _ (by omega)
  refine ⟨F,by simp [F],by simp [F,p.pos.ne',C.empty],fun i => (he i).many,?_⟩
  intro i hi
  rw [width_single] at hi
  have hh : Spells L (B+1) (p.size-i) (.dot :: F (i+1)) := by
    have hu := (he (i+1)).add (p:=.dot) (by trivial)
    rwa [Rod.size,show 1+(p.size-(i+1)) = p.size-i by omega] at hu
  exact hs ((he i).pad (Nat.le_succ _)) hh (by omega) (by omega)

lemma Rod.breakup (hp : p.bounded L) (hm : 1 ≤ M) (hx : M < p.size) :
    ∃ (u v : Rod) (k : ℕ) (hk : 2 ≤ k), p = u.join (.node k hk v) ∧
      u.bounded L ∧ v.bounded L ∧ k ≤ L ∧ v.size ≤ M ∧ M < k*v.size := by
  induction p with
  | dot => rw [size] at hx; omega
  | node i hi p ih =>
    rcases le_or_gt p.size M with hh|hh
    · exact ⟨.dot,p,i,hi,rfl,trivial,hp.2,hp.1,hh,hx⟩
    · obtain ⟨u,v,k,hk,e,h1,h2,h3,h4,h5⟩ := ih hp.2 hh
      exact ⟨.node i hi u,v,k,hk,by rw [e]; rfl,⟨hp.1,h1⟩,h2,h3,h4,h5⟩

lemma Switch.split (C : Code L H B) (hs : Switch L B H M S t) (hm : 1 ≤ M) (hS : 2 ≤ S)
    (hp : p.bounded L) (hx : min p.size M ≤ 2^H) (hy : p.size ≤ M^2) :
    Run L (3*B) (S+2*B) (2*t+1) [p] := by
  have hb := C.one
  rcases le_or_gt p.size M with he|he
  · rw [min_eq_left he] at hx
    exact (hs.run C hp hx he).pad (by omega) (by omega) (by omega)
  rw [min_eq_right he.le] at hx
  obtain ⟨u,v,k,hk,rfl,hu,hv,hl,hv',hy'⟩ := Rod.breakup hp hm he
  rw [Rod.join_size,Rod.size] at hy
  have hu' : u.size ≤ M := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < M)
    exact (Nat.mul_le_mul_left _ hy'.le).trans (by rwa [← sq])
  have ha := hs.run C hu (hu'.trans hx) hu'
  have hb' := hs.run C hv (hv'.trans hx) hv'
  have hd := Run.atom (p:=.node k hk .dot) (L:=L) (by simpa [Rod.size])
  exact (ha.tensor (hd.tensor hb')).pad (by omega) (by omega) (by omega)

end Erdos749.Cedar
