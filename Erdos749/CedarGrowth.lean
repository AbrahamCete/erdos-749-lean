import Erdos749.CedarDigits

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Add one base-H digit of spacing without paying a power loss.
Every late shell has the same physical length as before the lift. -/

def boost (c : Config) : Config := { c with D := c.D+1, deep := by omega }

lemma boost_R (c : Config) : (boost c).R = c.R*c.H := pow_succ _ _

lemma boost_M (c : Config) : c.M ≤ (boost c).M :=
  Nat.pow_le_pow_right c.hp (by dsimp [boost];omega)

def zoom (S : Shell c) : Shell (boost c) where
  e := S.e-1
  u := S.u*c.H
  lo := by
    rw [boost_R]
    have he := Nat.mul_le_mul_right c.H S.lo
    change 5*c.H*(c.R*c.H)+4 ≤ _
    rw [add_mul] at he
    rw [← mul_assoc]
    have := c.high;omega
  hi := by
    rw [boost_R]
    change S.u*c.H < 5*c.H*(c.R*c.H)*c.H
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right S.hi c.hp

lemma zoom_spaced (S : Shell c) : Spaced (zoom S) := by
  change c.H*(zoom S).b ∣ S.u*c.H*(zoom S).b
  rw [mul_assoc]
  exact dvd_mul_left _ _

lemma zoom_length (h : c.M ≤ S.n) : (zoom S).n = S.n := by
  have he : 0 < S.e := by
    by_contra! h'
    have hb : S.b = 1 := by rw [Shell.b,show S.e = 0 by omega,pow_zero]
    have hh := S.many
    rw [hb,mul_one] at hh
    omega
  change S.u*c.H*c.H^(S.e-1) = S.u*c.H^S.e
  rw [mul_assoc,← pow_succ',Nat.sub_add_cancel he]

lemma Batch.level {P : Plan (boost c)} (q : Batch P p e) (f : Table p)
    {G : Finset (Shell (boost c))} (hs : zoom S ∈ G) (hm : c.M ≤ S.n)
    (hl : S.n ≤ (c.R+1)*k) (hu : c.R*k ≤ S.n) :
    2^(Canopy.gain c e*k) ≤ (Erdos749.box (q.sequence f G) (2^(Canopy.spanBits c e*k))).card := by
  have hh : Orchard.bits e * (zoom S).n ≤ Canopy.spanBits c e*k := by
    rw [Canopy.spanBits,mul_assoc,zoom_length hm]
    exact Nat.mul_le_mul_left _ hl
  have h := q.count f hs (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  rw [zoom_length hm] at h
  rw [Canopy.gain,mul_assoc,pow_mul]
  exact ((Nat.pow_le_pow_left q.lo _).trans
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hu)).trans h

theorem Batch.growth {P : Plan (boost c)} (q : Batch P p e) (he : 0 < e) (hm : P.cap ≤ L) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*L) ∧
      ∀ α : ℝ, α * Canopy.spanBits c e < Canopy.gain c e →
        ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  let J := c.minimum + (boost c).M
  apply Cascade.geometric_growth (L:=J)
    (by unfold Canopy.spanBits Orchard.bits;exact Nat.succ_le_of_lt (by positivity))
    (Nat.mul_pos he (by have := c.rp;omega))
  intro B
  let U := (Icc J B).image (fun k => zoom (Canopy.upto c k))
  have hl (k) (hk : J ≤ k) : (boost c).M ≤ (Canopy.upto c k).n := by
    unfold J at hk
    exact (show (boost c).M ≤ k by omega).trans
      (Canopy.stages (c:=c) (k:=k) (by omega)).2.2
  have hh (S) (hs : S ∈ U) : (boost c).M ≤ S.n := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    have hh := hl k (mem_Icc.mp hk).1
    rwa [zoom_length ((boost_M c).trans hh)]
  have hw (S) (hs : S ∈ U) : Spaced S := by
    obtain ⟨k,-,rfl⟩ := mem_image.mp hs
    exact zoom_spaced _
  obtain ⟨f,hf⟩ := P.grant q.valid q.hp hw hh
  refine ⟨q.sequence f U,fun N => (q.cap hf N).trans (Nat.mul_le_mul_left _ hm),?_⟩
  intro k hk hk'
  have hu : zoom (Canopy.upto c k) ∈ U := mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,hk'⟩,rfl⟩
  obtain ⟨h1,h2,-⟩ := Canopy.stages (c:=c) (k:=k) (by unfold J at hk;omega)
  exact q.level f hu ((boost_M c).trans (hl k hk)) h1 h2

variable {γ : ℝ}

lemma fits {P : Plan (boost c)} (hγ : γ < Canopy.rate c) :
    ∃ e ≥ P.threshold, 0 < e ∧ γ * Canopy.spanBits c e < Canopy.gain c e := by
  let δ := (c.R:ℝ) - 2*γ*(c.R+1)
  have hd : 0 < δ := by
    have hh : 1/(2*((c.R:ℝ)+1)) < 1/2-γ := by unfold Canopy.rate at hγ;linarith
    rw [div_lt_iff₀ (by positivity)] at hh
    unfold δ;linarith
  obtain ⟨j,hj⟩ := exists_nat_gt ((8*γ*(c.R+1))/δ)
  let e := j+P.threshold+1
  have he : 0 < e := by unfold e;omega
  have hh : (8*γ*(c.R+1))/δ < e :=
    hj.trans_le (by exact_mod_cast (show j ≤ e by unfold e;omega))
  rw [div_lt_iff₀ hd] at hh
  refine ⟨e,by unfold e;omega,he,?_⟩
  rw [Canopy.spanBits,Canopy.gain,Orchard.bits]
  push_cast
  unfold δ at hh
  linarith

theorem power_growth {P : Plan (boost c)} (hm : P.cap ≤ L) (hγ : γ < Canopy.rate c) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*L) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^γ ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨e,he,he',ha⟩ := fits (P:=P) hγ
  obtain ⟨p,hp,⟨q⟩⟩ := batch he
  obtain ⟨A,hA,hc,hg⟩ := q.growth he' hm
  exact ⟨A,hA,hc,hg γ ha⟩

end Erdos749.Cedar
