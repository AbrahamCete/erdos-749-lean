import Erdos749.BasinDial

/-! A discounted mixed-sum estimate does not need a large empty
interval in the actual set. Only the product of the number of
plausible high letters and the old tray density matters. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

variable {r s : ZMod P}

variable {F : ℕ → Finset (ZMod P)}
open Erdos749.Trellis
open Erdos749.Beacon Real
variable {b B : ℝ} {M : Finset (Finset (ZMod P))}

variable {R C J : ℕ}

structure Invoice (m c : ℕ) (X Y : Finset ℕ) (K : ℕ) (a : ZMod P × ZMod P)
    (F : ℕ → Finset (ZMod P)) (C w : ℕ) (q : ℕ → ℕ) : Prop where
  cover : ∀ x y, Page.Covers (F x) (F y)
  cap : ∀ x y, Bound (F x) (F y) C
  history : ∀ t < w, ∀ i < 3, q t * Inlet.rate X Y K a F t i ≤ c*m

lemma arrange (hs : Source C J b B) (hc : 10*(b+B) ≤ c)
    (h : Clock P K m k j w)
    (hy : ∀ y ∈ Y, y < P*K) (hh : #Y ≤ u) (hu : u ≤ P) (hk : 2*K^2 ≤ u)
    (ht : 2*u ≤ K*2^(m-n)) (hn : n ≤ k)
    (q : ℕ → ℕ) (hx : ∀ t < w, #(board X P K t)*2^(q t) ≤ m*2^n) :
    ∃ (a : ZMod P × ZMod P) (F : ℕ → Finset (ZMod P)), Invoice m c X Y K a F C w q := by
  obtain ⟨a,ha⟩ := choose_atlas P K hy hh hu hk ht
  obtain ⟨Ω,_,_,f,g,hf,hg⟩ := hs.supply m P h.start h.prime_low h.prime_high _
    (sized ha h.menu (Nat.sub_le ..))
  obtain ⟨η,hη⟩ := synchronized hg hs.bpos w X Y K a (inside Y a) q
  refine ⟨a,fun x => f (η x),fun x y => hf.cover _ _,fun x y => hf.cap _ _,?_⟩
  intro t ht' i hi
  have hz := h.thin
  have hm := h.start
  have hd (x : ℕ) : demand m (gathered Y K a t i x) ≤ 1/(2:ℝ)^n := by
    simpa [gathered] using demand_le (k:=n) (j:=0) (ha _ (inside _ _ (request K a t x i)))
      (by omega) (by omega)
  exact charge hs.bpos hs.Bpos hc h.room h.roof (by omega)
    (hx t ht') hd (hη t ht' i hi)

end Erdos749.Basin
