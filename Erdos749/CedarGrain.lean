import Erdos749.CedarDrum
import Erdos749.CedarJump

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Two smooth integers whose ratio has a specified scale. -/

variable {A B : Finset ℕ}

def Smooth (L n : ℕ) :=
  ∃ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a ≤ L) ∧ l.prod = n

lemma Smooth.one (L : ℕ) : Smooth L 1 := ⟨[],by simp,by simp⟩

lemma Smooth.single (ha : 2 ≤ a) (ha' : a ≤ L) : Smooth L a :=
  ⟨[a],by simp [ha,ha'],by simp⟩

lemma Smooth.pos (h : Smooth L n) : 0 < n := by
  obtain ⟨l,hl,rfl⟩ := h
  exact List.prod_pos (fun _ hx => lt_of_lt_of_le (by decide : 0 < 2) (hl _ hx).1)

lemma Smooth.mul (ha : Smooth L a) (hb : Smooth L b) : Smooth L (a*b) := by
  obtain ⟨l,hl,rfl⟩ := ha
  obtain ⟨m,hm,rfl⟩ := hb
  exact ⟨l++m,fun a h => (List.mem_append.mp h).elim (hl _) (hm _),List.prod_append⟩

lemma Smooth.pow (ha : Smooth L a) (n) : Smooth L (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one _
  | succ n ih => rw [pow_succ]; exact ih.mul ha

lemma Smooth.prod {ι : Type*} (F : Finset ι) (f : ι → ℕ)
    (hf : ∀ a ∈ F, Smooth L (f a)) : Smooth L (∏ a ∈ F, f a) := by
  induction F using Finset.induction_on with
  | empty => rw [prod_empty]; exact one _
  | @insert a F ha ih =>
    rw [prod_insert ha]
    exact (hf _ (mem_insert_self ..)).mul (ih fun _ hx => hf _ (mem_insert_of_mem hx))

lemma chunk_small (hr : 4 ≤ r) (ha : A ⊆ range r) (hx : r^5 ≤ x) (hx' : x ≤ 2*r^15) :
    Smooth (r^18) (chunk r A t x) ∧ chunk r A t x ≤ (r^18)^r := by
  have hp : 0 < r := by omega
  have h1 : 2 ≤ x := (show 2 ≤ r by omega).trans ((Nat.le_self_pow (by decide) _).trans hx)
  have he (a) (ha' : a ∈ A) : r^10*(a-t)+x ≤ r^18 := by
    have hh : r^10*(a-t) ≤ r^15 := calc
      _ ≤ r^10*r := Nat.mul_le_mul_left _ (by have := mem_range.mp (ha ha'); omega)
      _ = r^11 := rfl
      _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
    have hw : 3*r^15 ≤ r^18 := calc
      _ ≤ r*r^15 := Nat.mul_le_mul_right _ (by omega)
      _ = r^16 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
    omega
  exact ⟨Smooth.prod A _ (fun a h => Smooth.single (by omega) (he a h)),
    (prod_le_pow_card A _ _ he).trans (Nat.pow_le_pow_right (by positivity)
      ((card_le_card ha).trans_eq (card_range _)))⟩

structure Grain (r i u v : ℕ) : Prop where
  low : Smooth (r^18) u
  high : Smooth (r^18) v
  small : u ≤ (r^18)^r
  fine : 2^i*v ≤ (2^i+1)*u
  coarse : (8*r*2^i+1)*u ≤ 8*r*2^i*v

lemma amplitude (hi : ¬ Flat i a b) (hi' : Flat i u v)
    (hd : distance a b ≤ 2*(r+1)*distance u v)
    (h1 : 3*u ≤ 4*a) (h2 : 3*v ≤ 4*b) (hr : 1 ≤ r) :
    2^i*max u v ≤ (2^i+1)*min u v ∧
    (8*r*2^i+1)*min u v ≤ 8*r*2^i*max u v := by
  have ha (a b : ℕ) : distance a b + min a b = max a b := by unfold distance; omega
  have hh : min a b < 2^i*distance a b := by
    by_contra! h
    apply hi
    have hw := congrArg (fun z => 2^i*z) (ha a b)
    have hn (p q : ℕ) (hp : p ≤ max a b) (hq : min a b ≤ q) :
        2^i*p ≤ (2^i+1)*q := by
      exact (Nat.mul_le_mul_left _ hp).trans
        ((show 2^i*max a b ≤ (2^i+1)*min a b by nlinarith).trans
          (Nat.mul_le_mul_left _ hq))
    exact ⟨hn _ _ (le_max_left ..) (min_le_right ..), hn _ _ (le_max_right ..) (min_le_left ..)⟩
  have h3 : min u v ≤ 2*min a b := by omega
  have h4 : min u v ≤ 8*r*2^i*distance u v := calc
    _ ≤ 2*min a b := h3
    _ ≤ 2*(2^i*(2*(r+1)*distance u v)) :=
      Nat.mul_le_mul_left 2 (hh.le.trans (Nat.mul_le_mul_left _ hd))
    _ = 4*(r+1)*(2^i*distance u v) := by ring
    _ ≤ 8*r*(2^i*distance u v) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  refine ⟨?_,?_⟩
  · rcases le_total u v with h|h
    · simpa [min_eq_left h,max_eq_right h] using hi'.2
    · simpa [min_eq_right h,max_eq_left h] using hi'.1
  · rw [← ha u v, mul_add, add_one_mul]
    omega

theorem grains (h : Pair r R A B t) (hr : 4 ≤ r) (hi : 4 ≤ i) (hi' : i ≤ R) :
    ∃ u v, Grain r i u v := by
  obtain ⟨x,hx,hx',hn,hf⟩ := excursion h hr hi hi'
  obtain ⟨j,hj,hj',hd⟩ := sample h.left h.right t x
  have hp : 0 < r := by omega
  have hh : 4*r*j^2 ≤ r^5 := calc
    _ ≤ 4*r*(2*r)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 16*r^3 := by ring
    _ ≤ r^2*r^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 2)
    _ = _ := by ring
  have hjl : j^2 ≤ r^5 :=
    (Nat.le_mul_of_pos_left _ (show 0 < 4*r by omega)).trans hh
  have hxl : x < x+j^2 := Nat.lt_add_of_pos_right (by positivity)
  have hxu : x+j^2 ≤ 2*r^15 := by
    have : r^5 ≤ r^15 := Nat.pow_le_pow_right hp (by decide)
    omega
  have h1 := bump (x := x) (d := j^2) (t := t) hp h.left (fun a _ => by omega)
  have h2 := bump (x := x) (d := j^2) (t := t) hp h.right (fun a _ => by omega)
  obtain ⟨h3,h4⟩ := amplitude hn (hf _ hxl) hd h1 h2 hp
  obtain ⟨hu,hu'⟩ := chunk_small (t:=t) hr h.left (hx.trans hxl.le) hxu
  obtain ⟨hv,hv'⟩ := chunk_small (t:=t) hr h.right (hx.trans hxl.le) hxu
  refine ⟨_,_,?_,?_,(min_le_left ..).trans hu',h3,h4⟩
  · exact (min_choice _ _).elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv)
  · exact (max_choice _ _).elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv)

end Erdos749.Cedar
