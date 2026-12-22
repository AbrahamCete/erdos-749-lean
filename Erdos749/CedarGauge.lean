import Erdos749.CedarGrain

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Greedy approximation from below, with the denominator as part of the target. -/

variable {B : ℕ}

def Net (L t B : ℕ) :=
  ∀ k z : ℕ, 0 < z → B*z ≤ k →
    ∃ n, Smooth L n ∧ n*z ≤ k ∧ t*k < (t+1)*(n*z)

lemma Net.binary (hL : 2 ≤ L) : Net L 1 1 := by
  intro k z hz hk
  let d := Nat.log 2 (k/z)
  have he : 1 ≤ k/z := (Nat.le_div_iff_mul_le hz).mpr hk
  refine ⟨2^d,(Smooth.single le_rfl hL).pow _,(Nat.le_div_iff_mul_le hz).mp
    (Nat.pow_log_le_self _ (by omega)),?_⟩
  have hh : k < 2^(d+1)*z :=
    (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_pow_succ_log_self (by decide) _)
  rw [pow_succ',mul_assoc] at hh
  simpa using hh

lemma walk (hd : (d+1)*u ≤ d*v) (hp : 0 < d) (N : ℕ) :
    (d+N)*u^N ≤ d*v^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hu : u ≤ v := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ (Nat.le_succ d)).trans hd) hp
    have hh : (d+(N+1))*u ≤ (d+N)*v := by nlinarith
    rw [pow_succ,pow_succ]
    calc
      _ = ((d+(N+1))*u)*u^N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hh
      _ = (d+N)*u^N*v := by ring
      _ ≤ _ := (Nat.mul_le_mul_right v ih).trans_eq (mul_assoc ..)

lemma stretch (h : Grain r i u v) (hr : 4 ≤ r) (ht : 2^i ≤ 16*t) :
    (t+1)*u^(128*r) ≤ t*v^(128*r) := by
  let d := 8*r*2^i
  let m := 128*r
  have hp : 0 < d := by unfold d; positivity
  have hh := walk h.coarse hp m
  have hw : d ≤ t*m := by unfold d m; nlinarith
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = (d*(t+1))*u^m := by ring
    _ ≤ (t*(d+m))*u^m := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ _ := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left t hh).trans_eq (by unfold d; ring)

lemma Net.refine (h : Net (r^18) t B) (hg : Grain r i u v) (hr : 4 ≤ r)
    (ht : 2^i ≤ 16*t) : Net (r^18) (2^i) (B*u^(128*r)) := by
  intro k z hz hk
  let m := 128*r
  have hu := hg.low.pos
  rw [mul_assoc] at hk
  obtain ⟨n,hn,hle,hnear⟩ := h k _ (by positivity) hk
  let f (j : ℕ) := n*(v^j*u^(m-j))
  have h0 : f 0*z ≤ k := by simpa [f,m,mul_assoc] using hle
  have hm : k < f m*z := by
    have hh := stretch hg hr ht
    apply Nat.lt_of_mul_lt_mul_left (a := t)
    refine hnear.trans_le ?_
    calc
      _ = n*((t+1)*u^m)*z := by ring
      _ ≤ n*(t*v^m)*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
      _ = _ := by simp [f]; ring
  let P (j : ℕ) := f j*z ≤ k
  let j := Nat.findGreatest P m
  have hj : P j := Nat.findGreatest_spec (P:=P) (Nat.zero_le m) h0
  have hj' : j < m := (Nat.findGreatest_le (P:=P) m).lt_of_ne (by
    intro he
    change j = m at he
    rw [he] at hj
    exact hm.not_ge hj)
  have hx : k < f (j+1)*z := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P:=P) (k:=j+1) (Nat.lt_succ_self j) hj')
  refine ⟨f j,hn.mul ((hg.high.pow _).mul (hg.low.pow _)),hj,
    (Nat.mul_lt_mul_of_pos_left hx (by positivity)).trans_le ?_⟩
  have he : m-j = m-(j+1)+1 := by omega
  unfold f
  rw [he,pow_succ,pow_succ]
  calc
    _ = 2^i*v * (n*v^j*u^(m-(j+1))*z) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hg.fine
    _ = _ := by ring

lemma Net.mono (h : Net L t B) (ha : B ≤ a) : Net L t a :=
  fun k z hz hk => h k z hz ((Nat.mul_le_mul_right z ha).trans hk)

def burden (r : ℕ) := ((r^18)^r)^(128*r)

lemma Net.series {U V : Finset ℕ} (h : Pair r R U V x) (hr : 4 ≤ r)
    (hi : 4 ≤ i) (hi' : i ≤ R) : Net (r^18) (2^i) (burden r ^ i) := by
  induction i,hi using Nat.le_induction with
  | base =>
    obtain ⟨u,v,hg⟩ := grains h hr le_rfl hi'
    have hL : 2 ≤ r^18 := (show 2 ≤ r by omega).trans (Nat.le_self_pow (by decide) _)
    apply ((Net.binary hL).refine hg hr (by decide)).mono
    rw [one_mul]
    exact (Nat.pow_le_pow_left hg.small _).trans (Nat.le_self_pow (by decide) _)
  | succ i hi ih =>
    obtain ⟨u,v,hg⟩ := grains h hr (by omega) hi'
    apply ((ih (by omega)).refine hg hr (by rw [pow_succ]; omega)).mono
    rw [pow_succ (burden r)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg.small _)

lemma cheap_base (hR : 32 ≤ R) : burden (R^4)^R ≤ 2^(R^16) := by
  unfold burden
  have hp : 0 < R := by omega
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  refine (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = 9216 * R^10 := by ring
    _ ≤ R^6 * R^10 := Nat.mul_le_mul_right _ ((show 9216 ≤ 32^6 by decide).trans
      (Nat.pow_le_pow_left hR _))
    _ = _ := by ring

theorem approximate (hR : 32 ≤ R) (hk : 2^(R^16) ≤ k) :
    ∃ n, Smooth ((R^4)^18) n ∧ n ≤ k ∧ 2^R*(k-n) ≤ k := by
  obtain ⟨A,B,t,h⟩ := pairing hR
  have hr : 4 ≤ R^4 := (show 4 ≤ R by omega).trans (Nat.le_self_pow (by decide) _)
  have he := Net.series h hr (show 4 ≤ R by omega) le_rfl
  obtain ⟨n,hn,hle,hn'⟩ := he k 1 (by decide) (by rw [mul_one]; exact (cheap_base hR).trans hk)
  rw [mul_one] at hle hn'
  refine ⟨n,hn,hle,?_⟩
  rw [Nat.mul_sub]
  rw [add_one_mul] at hn'
  omega

end Erdos749.Cedar
