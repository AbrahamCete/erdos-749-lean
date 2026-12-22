import Erdos749.SoundPeak

/-! Lifting a cyclic success to an ordinary sum. The estimates are on
every dyadic annulus in one growing interval of consecutive lengths. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}

open scoped Pointwise

def misses (U : Set ℕ) (n m : ℕ) := (Ico n m).filter fun t => t ∉ U + U

lemma missed {U : Set ℕ} : t ∈ misses U n m ↔ n ≤ t ∧ t < m ∧ t ∉ U+U := by
  simp [misses,and_assoc]

lemma lift_pair (hm : 0 < m) (ha : a < m) (hb : b < m) (hl : 17*m ≤ t)
    (hu : t < 128*m) (ht : a+b ≡ t [MOD m]) :
    ∃ i ∈ Icc 8 64, ∃ j ∈ Icc 8 64, a+m*i+(b+m*j)=t := by
  have hh : (a+b)/m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have he : 17 ≤ t/m := (Nat.le_div_iff_mul_le hm).mpr hl
  have hd : t/m < 128 := (Nat.div_lt_iff_lt_mul hm).mpr hu
  let k := t/m - (a+b)/m
  have hk : t=a+b+m*k := by
    have hu : t/m = (a+b)/m+k := by unfold k; omega
    calc
      _ = t%m+m*(t/m) := (Nat.mod_add_div ..).symm
      _ = (a+b)%m+m*((a+b)/m+k) := by rw [hu,show t%m=(a+b)%m from ht.symm]
      _ = _ := by rw [mul_add,← add_assoc,Nat.mod_add_div]
  have hw : 16 ≤ k ∧ k ≤ 128 := ⟨by unfold k; omega,(Nat.sub_le _ _).trans (by omega)⟩
  refine ⟨k/2,mem_Icc.mpr ⟨by omega,by omega⟩,k-k/2,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [show a+m*(k/2)+(b+m*(k-k/2))=a+b+m*(k/2+(k-k/2)) by ring,
    Nat.add_sub_of_le (Nat.div_le_self _ _)]
  exact hk.symm

lemma miss_limit {k : ℕ} (hk : k ≤ 128) {U : Set ℕ} {X : Finset ℕ}
    (hm : 0 < m) (hx : X ⊆ range m) (hi : ∀ a ∈ X, ∀ b ∈ Icc 8 64, a+m*b ∈ U)
    (hl : 17*m ≤ n) (hu : 2*n ≤ k*m) :
    #(misses U n (2*n)) ≤ k * #(blanks m X X) := by
  rw [← card_range k,← card_product]
  refine card_le_card_of_injOn (fun t => (t/m,t%m)) ?_ ?_
  · intro t ht
    change t ∈ misses U n (2*n) at ht
    have ht' := (missed (U := U) (t:=t) (n:=n) (m:=2*n)).mp ht
    have h₁ := ht'.1
    have h₂ := ht'.2.1
    have h₃ := ht'.2.2
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (h₂.trans_le hu)),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
    rintro ⟨⟨a,b⟩,hh⟩
    obtain ⟨ha,hb,hh⟩ := mem_ways.mp hh
    obtain ⟨i,hi',j,hj,hij⟩ := lift_pair hm (mem_range.mp (hx ha)) (mem_range.mp (hx hb))
      (hl.trans h₁) (h₂.trans_le (hu.trans (Nat.mul_le_mul_right m hk))) (hh.trans (Nat.mod_modEq t m))
    exact h₃ (Set.mem_add.mpr ⟨_,hi _ ha i hi',_,hi _ hb j hj,hij⟩)
  · intro a _ b _ he
    obtain ⟨hu,hv⟩ := Prod.mk.inj he
    rw [← Nat.mod_add_div a m,← Nat.mod_add_div b m,show a/m=b/m from hu,
      show a%m=b%m from hv]

namespace Production
variable {P : Production e R c}

def point (R d : ℕ) := 20*(R*2^d)

lemma band (hi : i < P.N) (hv : v ∈ (P.row i).levels) :
    let n := point R (P.stamp i v)
    #(misses (↑P.cast) n (2*n)) * amp e ≤ 48 * n := by
  let V := P.row i
  let X := V.page P.A (P.F i) P.S (min v V.h) (v-V.h)
  let m := P.unitAt i v
  obtain ⟨hl,hu⟩ := scale_unit hi v
  let n := point R (P.stamp i v)
  have hz : #(misses (↑P.cast) n (2*n)) ≤ 80 * #(blanks m X X) := by
    apply miss_limit (by decide) (V.size_pos ..) (V.inside ..)
    · intro a ha b hb
      exact P.cast_mem.mpr ⟨i,hi,v,hv,in_tower ha hb⟩
    · unfold n point; change 17*P.unitAt i v ≤ _; omega
    · unfold n point; change _ ≤ 80*P.unitAt i v; omega
  have g := Key.slot hv
  have ht := Key.page_near (P.draw _ hi) P.ballast.cover g.high g.short (P.F i)
  have hc : #(blanks m X X)*amp e ≤ m*12 := by
    change (#(blanks m X X):ℝ) ≤ (m:ℝ)*(12*Scale.error e) at ht
    rw [Scale.error,← mul_assoc,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at ht
    unfold amp
    exact_mod_cast ht
  change #(misses (↑P.cast) n (2*n))*amp e ≤ 48*n
  apply (Nat.mul_le_mul_right _ hz).trans
  rw [mul_assoc]
  unfold n point
  change #(blanks m X X)*amp e ≤ P.unitAt i v*12 at hc
  omega

theorem window (P : Production e R c) (hl : P.date 0 ≤ t) (hu : t < P.date P.N) :
    #(misses (↑P.cast) (point R t) (2*point R t)) * amp e ≤ 48 * point R t := by
  obtain ⟨i,hi,v,hv,rfl⟩ := P.lookup le_rfl hl hu
  exact band hi hv

end Production

end Erdos749.Sound
