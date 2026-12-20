import Erdos749.GlideLane

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

open Erdos749.Shear (frac tag log_rule)

/-- The precision m is now independent of the two prime lengths k,l.
In particular it need not be the shorter of the two. -/
lemma product_close (s : Tagged.Scheme) {k l m p q u v : ℕ} (ha : s.aligned m p q u v)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hp' : p ≤ s.P k) (hq' : q ≤ s.P l) (ht : tag p = tag u) (hs : tag q = tag v) :
    p*q ≤ u*v + 2*s.P k*s.P l / s.D^m := by
  have he : (↑(s.D^m):ℝ) * (log (↑(p*q):ℝ) - log (↑(u*v):ℝ)) < (↑(2:ℕ):ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    have hh : (s.early m p:ℝ) + s.early m q = s.early m u + s.early m v := by exact_mod_cast s.early_pair ha
    have h₁ := s.early_upper m p
    have h₂ := s.early_upper m q
    have h₃ := s.early_lower m u
    have h₄ := s.early_lower m v
    unfold frac at h₁ h₂ h₃ h₄
    rw [ht] at h₁
    rw [hs] at h₂
    push_cast at h₁ h₂ h₃ h₄
    linarith
  have hm := log_rule (Nat.mul_pos hp hq) (Nat.mul_pos hu hv) he
  have hx : p*q*2 ≤ 2*s.P k*s.P l := by
    rw [mul_comm _ 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hp' hq')
  rw [add_comm,← Nat.sub_le_iff_le_add,Nat.le_div_iff_mul_le (pow_pos s.D_pos _),Nat.sub_mul]
  omega

namespace Plan
variable (a : Plan) {i : Bool} {k l : ℕ} {u v : ℕ × ℕ}

def keys (i : Bool) (k l : ℕ) := a.primes i k ×ˢ a.primes i l
def stamp (i : Bool) (k l : ℕ) (u : ℕ × ℕ) : Link := (a.emit i k u.1, a.emit i l u.2)
def pairs (i : Bool) (k l : ℕ) := a.lane k i ×ˢ a.lane l i

lemma key_sub (i : Bool) (k l : ℕ) :
    a.keys i k l ⊆ a.clock.s.shell (a.v i k) ×ˢ a.clock.s.shell (a.v i l) := by
  intro z hz
  obtain ⟨p,q⟩ := mem_product.mp hz
  exact mem_product.mpr ⟨a.primes_in p,a.primes_in q⟩

lemma read {x : Link} (hx : x ∈ a.pairs i k l) : ∃ z ∈ a.keys i k l, a.stamp i k l z = x := by
  obtain ⟨p,q⟩ := mem_product.mp hx
  obtain ⟨p,hp,ep⟩ := mem_image.mp p
  obtain ⟨q,hq,eq⟩ := mem_image.mp q
  exact ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,Prod.ext ep eq⟩

def spread (i : Bool) (k l : ℕ) := 2^(a.bits i k+a.bits i l+1) / 2^(a.D*load i l)

lemma spread_zero (h : ¬ a.Live i k l) : a.spread i k l = 0 :=
  Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (lt_of_not_ge h))

lemma spread_pos (h : a.Live i k l) : 0 < a.spread i k l :=
  Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) h) (by positivity)

lemma spread_cost (h : a.Live i k l) : 6*a.spread i k l ≤ 2^a.cost i k l := by
  let m := a.D*load i l
  let n := a.bits i k+a.bits i l+1
  have hn : m ≤ n := h
  have hc : a.cost i k l = 3+(n-m) := by unfold cost; unfold n m at *; omega
  rw [hc,pow_add]
  apply Nat.mul_le_mul (by decide : 6 ≤ 2^3)
  change 2^n / 2^m ≤ _
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hn,pow_add]
  rw [Nat.mul_div_cancel _ (by positivity)]

lemma near (ht : l ≤ k) (hu : u ∈ a.keys i k l) (hv : v ∈ a.keys i k l)
    (ha : Aligned l (a.stamp i k l u) (a.stamp i k l v)) :
    u.1*u.2 ≤ v.1*v.2 + a.spread i k l := by
  have h : a.clock.s.aligned (load i l) u.1 u.2 v.1 v.2 := by
    intro j hj
    obtain ⟨t,h₁,h₂,h₃⟩ := at_row hj
    simpa [stamp,emit,h₁,h₁.trans_le ht,h₂,h₃] using ha t h₁
  obtain ⟨p,q⟩ := mem_product.mp (a.key_sub _ _ _ hu)
  obtain ⟨r,s⟩ := mem_product.mp (a.key_sub _ _ _ hv)
  have f := a.clock.s.selected (a.v i k)
  have g := a.clock.s.selected (a.v i l)
  have b := product_close a.clock.s h (f.prime _ p).pos (g.prime _ q).pos
    (f.prime _ r).pos (g.prime _ s).pos (f.size _ p) (g.size _ q) (f.common _ p _ r) (g.common _ q _ s)
  rw [a.clock.s.D_power] at b
  rw [spread,pow_succ,pow_add,mul_comm _ 2, ← mul_assoc]
  exact b

lemma pin {x y : Link} (ht : l < k) (h : ¬ a.Live i k l) (hx : x ∈ a.pairs i k l)
    (hy : y ∈ a.pairs i k l) (he : Aligned l x y) : x = y := by
  obtain ⟨u,hu,rfl⟩ := a.read hx
  obtain ⟨v,hv,rfl⟩ := a.read hy
  have eq : u.1*u.2 = v.1*v.2 := by
    have := a.near ht.le hu hv he
    have := a.near ht.le hv hu he.symm
    have := a.spread_zero h
    omega
  rcases a.clock.s.swapped (a.key_sub _ _ _ hu) (a.key_sub _ _ _ hv) eq with z|z
  · rw [z]
  · have hh := (mem_product.mp hu).1
    rw [z] at hh
    exact (ht.ne' (a.frame.unique_time hh (mem_product.mp hv).2)).elim

end Plan

end Erdos749.Glide
