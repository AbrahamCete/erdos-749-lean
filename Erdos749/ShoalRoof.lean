import Erdos749.ShoalHeader
import Erdos749.GroveEnlarge

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Packets

/-- The suffix to be attached to a header. Its length is measured
in shell indices, not in integers. -/
structure Roof (K : ℕ) (A : Set ℕ) : Prop where
  pos : 1 ≤ K
  cover : ∀ t, t ∈ A+A
  size : ∀ x : ℕ, 0 < x → preCount A x ≤ (K:ℝ)*√x
  cap : ∀ m t, t < 4^2^m → sumRep A t ≤ K*Fjord.pace m

theorem roof : ∃ K A, Roof K A := by
  obtain ⟨A,K,h,hc,_,hb⟩ := Fjord.thin (by decide : 1≤1)
  exact ⟨K+1,A,by omega,h,fun x hx => (hc x hx).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ K) (by positivity)),
    fun m t ht => (hb m t ht).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))⟩

def attic (A : Set ℕ) (n : ℕ) := box A (3*4^run n)
def lifts (A : Set ℕ) (n : ℕ) := Grove.pair (attic A n)
def house (A : Set ℕ) (P : Plate n) := Grove.slab (store P) (attic A n)

variable {A : Set ℕ} {P : Plate n}

lemma attic_mem : x ∈ attic A n ↔ x < 3*4^run n ∧ x ∈ A := by simp [attic,box]

lemma attic_bound (hx : x ∈ attic A n) : x+3 ≤ 4^(run n+1) := by
  have hh : 4 ≤ 4^run n := (pow_one 4).symm.le.trans (Nat.pow_le_pow_right (by decide)
    (run_pos n))
  rw [pow_succ]
  have := (attic_mem.mp hx).1
  omega

lemma extent (hx : x ∈ house A P) : 4^n ≤ x ∧ x < 4^(n+run n+1) :=
  by rw [Nat.add_assoc]; exact Grove.extent (fun _ => attic_bound) hx

lemma house_mem (hx : x ∈ house A P) :
    (x:Word n) ∈ store P ∧ x/4^n ∈ lifts A n := by
  obtain ⟨p,hp,u,hu,rfl⟩ := Fjord.mem_join.mp hx
  rw [Fjord.low_attach,Fjord.attach,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt p.val_lt,zero_add,add_zero]
  exact ⟨hp,hu⟩

lemma house_empty (A : Set ℕ) (n : ℕ) : house A (nap n) = ∅ := by
  simp [house,Grove.slab,Fjord.join]

lemma Roof.size_lifts (h : Roof K A) (n : ℕ) :
    (lifts A n).card ≤ 4*K * 2^run n := by
  have hh : (attic A n).card ≤ K * 2^(run n+1) := by
    have hu := h.size (3*4^run n) (by positivity)
    have he : √(↑(3*4^run n : ℕ)) ≤ (2:ℝ)^(run n+1) := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      rw [← pow_mul,mul_comm (run n+1),pow_mul]
      norm_num
      rw [pow_succ]
      nlinarith [show (0:ℝ) < 4^run n by positivity]
    unfold preCount at hu
    unfold attic
    exact_mod_cast hu.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K))
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (card_image_le.trans hh) (card_image_le.trans hh)).trans
  rw [pow_succ]
  exact le_of_eq (by ring)

lemma Roof.cap_attic (h : Roof K A) (n t : ℕ) :
    Packets.ways (attic A n) (attic A n) t ≤ 16*K*run n := by
  let m := 700*bits n
  have hr : run n = 2^m := rfl
  rcases (solutions (attic A n) (attic A n) t).eq_empty_or_nonempty with he|⟨⟨x,y⟩,hx⟩
  · simp [Packets.ways,he]
  obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hx
  dsimp only at hx hy he
  have ht : t < 4^2^(m+2) := by
    have hu := (attic_mem.mp hx).1
    have hv := (attic_mem.mp hy).1
    have hd : run n+2 ≤ 2^(m+2) := by
      rw [hr,pow_add]
      have : 0 < 2^m := by positivity
      omega
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 4) hd)
    rw [pow_add]
    omega
  have hc : Fjord.pace (m+2) ≤ 16*run n := by
    have := Nat.lt_two_pow_self (n:=m)
    unfold Fjord.pace
    have hh := Nat.div_le_self (2^(m+2+1)) (m+2+1)
    rw [hr]
    rw [show m+2+1=m+3 by omega,pow_add] at hh ⊢
    omega
  apply le_trans _ ((h.cap _ _ ht).trans ((Nat.mul_le_mul_left _ hc).trans_eq (by ring)))
  rw [sumRep_eq]
  apply card_le_card
  intro z hz
  obtain ⟨⟨ha,hb⟩,hh⟩ := mem_solutions.mp hz
  exact mem_filter.mpr ⟨mem_antidiagonal.mpr hh,(attic_mem.mp ha).2,(attic_mem.mp hb).2⟩

lemma Roof.fill (h : Roof K A) (hs : Fjord.Deck C (store P))
    (hl : 3*4^n ≤ t) (hu : t < 3*4^(n+run n)) :
    ∃ x ∈ house A P, ∃ y ∈ house A P, x+y=t := by
  have ht : t ∈ Grove.strip n (3*4^run n) := by
    refine mem_Ico.mpr ⟨hl,hu.trans_le ?_⟩
    rw [pow_add]
    rw [add_mul]
    exact le_trans (le_of_eq (by ring)) (Nat.le_add_right ..)
  obtain ⟨hm,he⟩ := Grove.digit ht
  obtain ⟨x,hx,y,hy,hsum⟩ := Set.mem_add.mp (h.cover (t/4^n-3))
  obtain ⟨u,hu,v,hv,hz⟩ := Grove.fill hs
    (attic_mem.mpr ⟨by omega,hx⟩ : x ∈ attic A n)
    (attic_mem.mpr ⟨by omega,hy⟩) (Nat.mod_lt t (by positivity))
  exact ⟨u,hu,v,hv,hz.trans (by rw [hsum,he])⟩

lemma Roof.same (h : Roof K A) (hs : Fjord.Deck C (store P)) (t : ℕ) :
    Packets.ways (house A P) (house A P) t ≤ C*(4*(16*K*run n)) :=
  Grove.same hs (h.cap_attic n) t

end Erdos749.Shoal
