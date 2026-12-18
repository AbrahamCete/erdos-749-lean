import Erdos749.PartnerSeries

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {W : Finset (Set ℕ)}
variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-! The prefix estimate holds at every sufficiently large cutoff,
including points inside a gap between successive blocks. -/

def width (g l i : ℕ) := 2*size g l i^2
def constant (g l : ℕ) := (2*l^4*2^(4*g+2))^g

lemma width_eq (g l i : ℕ) : width g l i = 2*l^4*(2^i)^(4*g+2) := by
  unfold width size length mass
  rw [show 4*g+2=2*g*2+2 by ring,pow_add _ (2*g*2),pow_mul (2^i) (2*g)]
  ring

lemma next_power (g l i : ℕ) :
    width g l (i+1)^g = constant g l * mass g i ^ (2*g+1) := by
  rw [width_eq,pow_succ 2 i,mul_pow (2^i),show 2*l^4*((2^i)^(4*g+2)*2^(4*g+2)) =
    (2*l^4*2^(4*g+2))*(2^i)^(4*g+2) by ring,mul_pow]
  unfold constant mass
  rw [← pow_mul (2^i),← pow_mul (2^i),show (4*g+2)*g = 2*g*(2*g+1) by ring]

lemma hits_width (hl : 0 < l) (g i : ℕ) : i < width g l i := by
  rw [width_eq]
  exact Nat.lt_two_pow_self.trans_le ((Nat.le_self_pow (by omega : 4*g+2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))

lemma bracket (hl : 0 < l) (ht : width g l 0 ≤ N) :
    ∃ i : ℕ, width g l i ≤ N ∧ N < width g l (i+1) := by
  have hh : ∃ j, N < width g l j := ⟨N,hits_width hl g N⟩
  have hu := Nat.find_spec hh
  have hv : Nat.find hh ≠ 0 := by intro h; rw [h] at hu; omega
  exact ⟨Nat.find hh-1,le_of_not_gt (Nat.find_min hh (by omega)),
    by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hh)]⟩

def strong (B : Set ℕ) (g : ℕ) :=
  ∃ C : ℕ, ∀ᶠ N in atTop, N^g ≤ C*(box B N).card^(2*g+1)

lemma count_growth (h : data W g p c d) :
    ∀ᶠ N in atTop, N^g ≤ constant g (stretch W c d p) *
      (box (total (pieces h)) N).card^(2*g+1) := by
  let l := stretch W c d p
  have hl : 0 < l := by unfold l stretch factor; positivity
  filter_upwards [eventually_ge_atTop (width g l 0)] with N hN
  obtain ⟨i,hi,hu⟩ := bracket hl hN
  have hx : done W (pieces h i) g (price g p) (base l i) (mass g i) (size g l i) :=
    (stage h i).property
  have he : pieces h i ⊆ box (total (pieces h)) N :=
    fun _ ha => mem_box.mpr ⟨(mem_range.mp (hx.loc ha)).trans_le hi,i,ha⟩
  refine (Nat.pow_le_pow_left hu.le g).trans ?_
  rw [next_power]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hx.many.trans (card_le_card he)) _)

lemma preserved (h : data W g p c d) (i : ℕ) :
    box (total (pieces h)) (width g (stretch W c d p) i) ⊆ pieces h i := by
  let l := stretch W c d p
  have hm : Monotone (size g l) := monotone_nat_of_le_succ (fun j => by
    have := size_next h.positive l j
    omega)
  intro x hx
  obtain ⟨hl,j,hj⟩ := mem_box.mp hx
  change x < 2*size g l i^2 at hl
  induction j with
  | zero => exact increasing h (Nat.zero_le i) hj
  | succ j ih =>
    rcases lt_or_ge j i with hh|hh
    · exact increasing h hh hj
    have hu := (Nat.mul_le_mul_left 2 (hm hh)).trans (size_next h.positive l j)
    exact ih ((more h (stage h j).property).choose_spec.2.1 x hj
      (by change x < size g l (j+1)^2; nlinarith only [hl,Nat.pow_le_pow_left hu 2]))

def thin (B : Set ℕ) (g : ℕ) :=
  ∃ C : ℕ, ∀ᶠ N in atTop, (box B N).card^(2*g+1) ≤ C*N^g

lemma count_control (h : data W g p c d) : thin (total (pieces h)) g := by
  let l := stretch W c d p
  have hl : 0 < l := by unfold l stretch factor; positivity
  refine ⟨(2*2^(2*g))^(2*g+1),?_⟩
  filter_upwards [eventually_ge_atTop (width g l 0)] with N hN
  obtain ⟨i,hi,hu⟩ := bracket hl hN
  have hx : done W (pieces h (i+1)) g (price g p) (base l (i+1)) (mass g (i+1))
      (size g l (i+1)) := (stage h (i+1)).property
  have hs : box (total (pieces h)) N ⊆ pieces h (i+1) := by
    refine Subset.trans ?_ (preserved h (i+1))
    intro x h
    obtain ⟨hn,hb⟩ := mem_box.mp h
    exact mem_box.mpr ⟨hn.trans hu,hb⟩
  have hh : mass g i ^ (2*g+1) ≤ N^g := by
    rw [width_eq] at hi
    have ht := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*l^4)).trans hi
    unfold mass
    rw [← pow_mul,show 2*g*(2*g+1)=(4*g+2)*g by ring,pow_mul (2^i) (4*g+2)]
    exact Nat.pow_le_pow_left ht _
  have he := (card_le_card hs).trans hx.small
  have hm : 2*mass g (i+1) = 2*2^(2*g)*mass g i := by
    unfold mass
    rw [pow_succ 2 i,mul_pow]
    ring
  rw [hm] at he
  refine (Nat.pow_le_pow_left he _).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ hh

end Erdos749.Trap.Partner
