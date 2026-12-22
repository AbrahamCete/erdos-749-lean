import Erdos749.BasinMounting

/-! The only input beyond global representation and coverage
bounds is a sliding-window estimate on the high template. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

variable {b B : ℝ}

lemma join (hs : Beacon.Source C J b B) (hc : 10*(b+B) ≤ c)
    (hC : Ready e c C) (hD : mature e d) (D : Production e R d)
    (h : Window e s) (hy : Base Y s e)
    (hp : P.Prime) (o : Opening e s P D.dawn m k)
    (hq : quiet D.cast D.dawn P k e s) : ∃ Z, Stage Y Z s e c := by
  have : Fact P.Prime := ⟨hp⟩
  have : NeZero D.dawn := ⟨(lt_of_lt_of_le (Nat.two_pow_pos _) D.early).ne'⟩
  obtain ⟨a,F,p⟩ := choose hs hc h o D.early (D.peak hD) hq hy.ends hy.global
  exact mount (X:=load D.cast D.dawn a F) o h hC hy
    (fun _ hz => (o.clear h).2.trans (load_ge (a:=a) (F:=F) (X:=D.cast) hz))
    (intrinsic p.cap (D.peak hD) D.dawn a)
    (fun _ ht => p.mixed h o hy.ends ht)
    (fun _ ht h' => p.distant h o hy.ends hC.previous ht h')
    (fun _ hz => cover D h o (a:=a) p.cover hz)

def flatTemplate (D : Production e R d) :=
  ∀ s P m k, Window e s → Opening e s P D.dawn m k → quiet D.cast D.dawn P k e s

def supply (e : ℕ) := ∃ R d, mature e d ∧ ∃ D : Production e R d, flatTemplate D

def step (c e : ℕ) := ∀ s, Window e s → ∀ Y : Finset ℕ, Base Y s e → ∃ Z, Stage Y Z s e c

lemma can_pass (h : ∀ᶠ e in atTop, supply e) :
    ∃ c, ∀ᶠ e in atTop, step c e := by
  obtain ⟨C,J,b,B,hs⟩ := Beacon.supply
  obtain ⟨c,hc⟩ := exists_nat_ge (10*(b+B))
  refine ⟨c,?_⟩
  filter_upwards [h,ready_late c C] with e h hC
  obtain ⟨R,d,hd,D,hD⟩ := h
  intro s hw Y hy
  obtain ⟨P,m,k,hP,ho⟩ := fresh hw D.late (lt_of_lt_of_le (Nat.two_pow_pos _) D.early)
  exact join hs hc hC hd D hw hy hP ho (hD _ _ _ _ hw ho)

end Erdos749.Basin
