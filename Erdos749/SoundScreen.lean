import Erdos749.SoundAperture

/-! A later screen is a set of allowed residues in the next place.
The cost uses the actual old lift, even if its unused later residues
have no algebraic description. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

variable {p M S h t w l : ℕ} [Fact p.Prime] {T : Finset ℕ}
  {B : Finset (ZMod p)} {U : Finset (ZMod h)}

lemma cancel_sum {i j : ℕ} (hi : i ≤ t) (hj : j ≤ t)
    (ht : t-i ≡ t-j [MOD l]) : i ≡ j [MOD l] :=
  ht.add_left_cancel (by rw [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj])

theorem screen (hS : 0 < S) (hh : 0 < h) (hc : Nat.Coprime (M*S) h)
    (hn : ((M*(S*h):ℕ) : ZMod p) ≠ 0) (hb : Flat B (M*(S*h)) (S*h))
    (τ : ZMod p)
    (hr : ∀ i ∈ T, i < M*p*w ∧ i ≤ t ∧ (i:ZMod p) - τ ∈ B)
    (ht : ∀ i ∈ T, (t-i) % (M*S) = l ∧ ((t-i:ℕ) : ZMod h) ∈ U) :
    #T * (S*h) ≤ w * #U * (5 * #B) := by
  have hm : 0 < M := Nat.pos_of_ne_zero (by intro he; simp [he] at hn)
  have hp := (Fact.out : p.Prime).pos
  let f (i : ℕ) := (i/(M*p), ((t-i:ℕ) : ZMod h))
  have hf (i : ℕ) (hi : i ∈ T) : f i ∈ range w ×ˢ U :=
    mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [mul_comm w]; exact (hr i hi).1)),(ht i hi).2⟩
  rw [← card_range w,← card_product]
  apply slices f hf
  intro V hV he
  rcases V.eq_empty_or_nonempty with hv|⟨j,hj⟩
  · simp [hv]
  refine aperture (a:=M*p*(j/(M*p))) (Nat.mul_pos hS hh) hn hb τ ?_ ?_
  · intro i hi
    have hu : i/(M*p) = j/(M*p) := congrArg Prod.fst (he i hi j hj)
    rw [← hu]
    refine ⟨Nat.mul_div_le i _,?_,(hr i (hV hi)).2.2⟩
    rw [← mul_add_one]
    exact Nat.lt_mul_div_succ i (by positivity)
  · intro i hi k hk
    have hg : ((t-i:ℕ) : ZMod h) = ((t-k:ℕ) : ZMod h) :=
      congrArg Prod.snd (he i hi k hk)
    rw [← mul_assoc]
    refine cancel_sum (hr i (hV hi)).2.1 (hr k (hV hk)).2.1 ?_
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨(ht i (hV hi)).1.trans (ht k (hV hk)).1.symm,(ZMod.natCast_eq_natCast_iff ..).mp hg⟩

lemma weight_of_translation (B : Finset (ZMod p)) (x : ZMod p) :
    (𝔼 s : ZMod p, if x-s ∈ B then (1:ℝ) else 0) = (#B:ℝ) / p := by
  have he := Fintype.expect_equiv (Equiv.subLeft x)
    (fun s => if x-s ∈ B then (1:ℝ) else 0)
    (fun s => if s ∈ B then (1:ℝ) else 0) (fun _ => rfl)
  rw [he,expect_eq_sum_div_card,sum_boole,filter_mem_eq_inter,univ_inter,card_univ,ZMod.card]

def loadAt (B : Finset (ZMod p)) (T : Finset ℕ) (t : ℕ) (s : ZMod p) :=
  #{i ∈ T | ((t-i:ℕ) : ZMod p) - s ∈ B}

theorem mean_load (B : Finset (ZMod p)) (T : Finset ℕ) (t : ℕ) :
    (𝔼 s, (loadAt B T t s : ℝ)) = (#T:ℝ) * (#B/p) := by
  simp only [loadAt,← sum_boole,expect_sum_comm,weight_of_translation,sum_const,nsmul_eq_mul]

end Erdos749.Sound
