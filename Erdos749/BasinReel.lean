import Erdos749.BasinInvoice

/-! Roll the actual preceding set into a single low rectangle. The
quotient of an old element is recorded as a bounded translation,
not counted in the exponential moment. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

def rolled (Y : Finset ℕ) (u : ℕ) := Y.image (· % u)

lemma rolled_bound (hu : 0 < u) (y : ℕ) (h : y ∈ rolled Y u) : y < u := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact Nat.mod_lt _ hu

lemma adjust (hu : 0 < u) (hy : ∀ y ∈ Y, y < 512*u)
    (h : ∀ v ≤ t, t ≤ v + 512*u → Costs (PairAt X (rolled Y u) v) n) :
    Costs (PairAt X Y t) (512*n) := by
  let G (i : ℕ) := PairAt X (rolled Y u) (t-i*u)
  rw [← card_range 512]
  apply Costs.uniform _ G
  · rintro x ⟨hx,y,hy',he⟩
    refine ⟨y/u,mem_range.mpr ((Nat.div_lt_iff_lt_mul hu).mpr (hy y hy')),
      hx,_,mem_image_of_mem (fun z => z%u) hy',?_⟩
    have hh := Nat.mod_add_div y u
    rw [mul_comm] at hh
    omega
  · intro i hi
    have hh := Nat.mul_le_mul_right u (mem_range.mp hi).le
    exact h _ (Nat.sub_le ..) (by omega)

lemma spread_charge (hk : 0 < K)
    (h : ∀ v ≤ t, t ≤ v + 3*(P*K) → Costs (PairAt X Y v) n) :
    Costs (PairAt (Inlet.spread X K P) Y t) (6*n) := by
  let G (i u : ℕ) := P*i ≤ u ∧ PairAt X Y (t-P*i) (u-P*i)
  refine (Costs.uniform (pins K) G ?_ ?_).weaken (Nat.mul_le_mul_right _ (pins_card _))
  · rintro u ⟨hu,v,hv,he⟩
    obtain ⟨i,hi,x,hx,rfl⟩ := spread_iff.mp hu
    exact ⟨i,hi,by omega,by simpa only [add_tsub_cancel_right] using hx,
      v,hv,by omega⟩
  intro i hi
  have hh : i ≤ 3*K := by
    unfold pins at hi
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp hi
    simp only [mem_product,mem_range] at hab
    obtain ⟨ha,hb⟩ := hab
    rw [← he]
    change a*K+b ≤ _
    interval_cases a <;> simp only [zero_mul,one_mul] <;> omega
  have hh' : P*i ≤ 3*(P*K) := (Nat.mul_le_mul_left P hh).trans (by rw [mul_left_comm])
  exact (h (t-P*i) (by omega) (by omega)).pull (fun u => u-P*i)
    (fun _ hx => hx.2) (fun _ _ hx hy he => by unfold G at hx hy; omega)


variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}
    {F : ℕ → Finset (ZMod P)}

lemma sweep (hy : ∀ y ∈ Y, y < 512*(P*K))
    (h : ∀ v ≤ t, t ≤ v + 515*(P*K) →
      ∀ i < 3, Inlet.rate X (rolled Y (P*K)) K a F v i ≤ n) :
    Costs (PairAt (load X K a F) Y t) (6*(512*(3*n))) := by
  have hp := Nat.mul_pos (pos P) (NeZero.pos K)
  apply spread_charge (NeZero.pos _)
  intro v hv ht
  apply adjust hp hy
  intro u hu hv'
  exact rebate (rolled_bound hp) a F u (h u (by omega) (by omega))

end Erdos749.Basin
