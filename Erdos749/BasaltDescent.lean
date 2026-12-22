import Erdos749.BasaltBranch

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

structure Survey (F : Finset ℕ) (w : ℕ) where
  pos : 0 < w
  upper : w ≤ 4
  read : ℕ → ℕ → ℕ
  alphabet : ∀ i, ∃ S, Stencil F (read i) S ∧ S.card ≤ 2^(w*2^i)

variable (W : Survey F w)

def mass (a m x : ℕ) : ℝ :=
  ∑ i ∈ range m, (score F (W.read (a+i)) x : ℝ)/2^(a+i)

lemma mass_succ (a m x : ℕ) :
    mass W a (m+1) x = mass W (a+1) m x + score F (W.read a) x/2^a := by
  unfold mass
  rw [sum_range_succ']
  simp [Nat.add_comm,Nat.add_left_comm]

lemma sink (hu : U.Nonempty) (h : 2^t * height U ≤ height G) :
    t+rank U ≤ rank G := by
  obtain ⟨x,hx⟩ := hu
  have hh : 2^(t+rank U) ≤ height G := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (rank_lower hx)).trans h
  have hr := rank_upper G
  rw [mul_comm,← pow_succ] at hr
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hh.trans_lt hr))

def charge (w h a b : ℕ) : ℝ := (w:ℝ)*h+(2*b+4*a+22)/2^a

lemma offset {b' : ℕ} (h : j+b' ≤ 2*b+2*a+9+t*w*2^a) (hl : t+u ≤ v) :
    charge w u (a+1) b' + (j:ℝ)/2^a ≤ charge w v a b := by
  have he : (j:ℝ)+b' ≤ 2*b+2*a+9+t*w*2^a := by exact_mod_cast h
  have hf : (t:ℝ)+u ≤ v := by exact_mod_cast hl
  have hp := mul_le_mul_of_nonneg_right hf (show 0 ≤ (w:ℝ)*2^a by positivity)
  unfold charge
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  nlinarith only [he,hp]

/-- Every subset of relative size at least 2^(-b) contains a light
point, even though its fibre sizes refer to the ambient set. -/
theorem descent (hf : G ⊆ F) (hg : G.Nonempty) (hc : F.card ≤ 2^b*G.card) (a m : ℕ) :
    ∃ x ∈ G, mass W a m x ≤ charge w (rank G) a b := by
  induction m generalizing a G b with
  | zero =>
    obtain ⟨x,hx⟩ := hg
    exact ⟨x,hx,by simp [mass];unfold charge;positivity⟩
  | succ m ih =>
    obtain ⟨S,hS,hs⟩ := W.alphabet a
    obtain ⟨U,δ,b',hu,hn,hh,ht,he⟩ := branch hS W.pos W.upper hs hf hg hc
    obtain ⟨x,hx,hx'⟩ := ih (hu.trans hf) hn hh (a+1)
    refine ⟨x,hu hx,?_⟩
    rw [mass_succ]
    exact (add_le_add_left hx' _).trans (offset (he x hx) (sink hn ht))

end Erdos749.Basalt
