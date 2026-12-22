import Erdos749.SoundPayment

/-! A finite arc with all its shifts chosen. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}


namespace Guard

variable {G : Arc e}

def row (g : Guard G R) (i : ℕ) : Key e R :=
  if hi : i < G.N then g.key hi else g.key G.length

lemma row_ok (g : Guard G R) (hi : i < G.N) : g.row i = g.key hi := dite_eq_left hi

lemma row_path (g : Guard G R) (hij : i < j) (hj : j < G.N) :
    (g.row i).Path (g.row j) := by
  rw [g.row_ok (hij.trans hj),g.row_ok hj]
  exact g.path _ _ hij

def Honored (g : Guard G R) (A : Finset (ZMod R)) (S : WordSet (Tags e)) (c n : ℕ)
    (F : ℕ → ℕ → ZMod R) := ∀ j < n, ∀ i < j, (g.row i).Paid (g.row j) A (F i) (F j) S c

lemma spend [Fact R.Prime] (g : Guard G R) (hA : Ballast e R c A)
    (hc : 0 < c) (he : 340*c ≤ 2^e) (s : ∀ i < G.N, (g.row i).Drawn S)
    (hn : n ≤ G.N) : ∃ F, g.Honored A S c n F := by
  induction n with
  | zero => exact ⟨fun _ _ => 0,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih (by omega)
    obtain ⟨τ,hτ⟩ := Key.payment (s n hn) hA hc he
      ((Nat.le_of_succ_le hn).trans G.steps) (fun i : Fin n => g.row i)
      (fun i => s _ (i.isLt.trans hn)) (fun i => g.row_path i.isLt hn) (fun i => F i)
    refine ⟨Function.update F n τ,?_⟩
    intro j hj i hi
    rw [Function.update_of_ne (show i ≠ n by omega)]
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|hj
    · rw [Function.update_self]
      exact hτ ⟨i,hi⟩
    · rw [Function.update_of_ne hj.ne]
      exact hF _ hj _ hi

end Guard

structure Production (e R c : ℕ) where
  G : Arc e
  gate : Guard G R
  A : Finset (ZMod R)
  S : WordSet (Tags e)
  F : ℕ → ℕ → ZMod R
  ballast : Ballast e R c A
  draw : ∀ i < G.N, (gate.row i).Drawn S
  paid : gate.Honored A S c G.N F

theorem production : ∃ c > 0, ∀ e : ℕ, 2048 ≤ e → 340*c ≤ 2^e →
    ∃ R : ℕ, Nonempty (Production e R c) := by
  obtain ⟨c,hc,h⟩ := ballast
  refine ⟨c,hc,?_⟩
  intro e he he'
  obtain ⟨G⟩ := walking he
  obtain ⟨R,_,A,hA⟩ := h e he
  let g := hA.guard G
  obtain ⟨S,hs⟩ := g.sample
  have hh (i : ℕ) (hi : i < G.N) : (g.row i).Drawn S := by
    rw [g.row_ok hi]; exact hs i hi
  obtain ⟨F,hF⟩ := g.spend hA hc he' hh le_rfl
  exact ⟨R,⟨G,g,A,S,F,hA,hh,hF⟩⟩

namespace Production
variable (P : Production e R c)

abbrev N := P.G.N
abbrev row := P.gate.row

def scene (i v : ℕ) := (P.row i).stage P.A (P.F i) P.S v
def block (i : ℕ) := (P.row i).levels.biUnion (P.scene i)
def cast := (range P.N).biUnion P.block

lemma adjacent (hi : i+1 < P.N) : (P.row i).C=(P.row (i+1)).B := by
  unfold row
  rw [P.gate.row_ok hi,P.gate.row_ok (by change i < P.N; omega : i < P.G.N)]
  rfl

lemma road (hij : i < j) (hj : j < P.N) : (P.row i).Path (P.row j) :=
  P.gate.row_path hij hj

end Production

end Erdos749.Sound
