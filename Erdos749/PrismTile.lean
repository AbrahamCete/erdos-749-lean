import Erdos749.PrismParameters

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

/-! Almost flat cyclic upper convolution, with an arbitrarily large
relative deficit at *every* double of a retained vertex. No independence
is assumed between the carries of an ordinary cyclic addition. -/

variable {a ε : ℝ} {d l : ℕ}

lemma choose_depth (ha : 0 < a) (he : 0 < ε) :
    ∃ d ≥ 2, ∃ l : ℕ, 0 < l ∧ 1-a < relief d ∧ 1-ε < (1-waste d^l)^2 := by
  obtain ⟨d,hd,hr⟩ := ((eventually_ge_atTop 2).and
    (relief_limit.eventually_const_lt (sub_lt_self _ ha))).exists
  have hh : Tendsto (fun l : ℕ => (1-waste d^l)^2) atTop (𝓝 1) := by
    simpa using ((waste_limit hd).const_sub 1).pow 2
  obtain ⟨l,hl,hh'⟩ := ((eventually_gt_atTop 0).and
    (hh.eventually_const_lt (sub_lt_self _ he))).exists
  exact ⟨d,hd,l,hl,hr,hh'⟩

lemma stretch (hd : 2 ≤ d) (ha : 0 ≤ a) (h₁ : 1-a < relief d)
    (h₂ : 1-ε < (1-waste d^l)^2) (K : ℕ) :
    ∃ s : Mesh a, K ≤ s.U ∧ (s.F.card:ℝ) = waste d * s.S.card ∧
      1-ε < (1-waste d^l)^2 * ((s.S.card:ℝ)^2 / (s.L*(s.U:ℝ)))^l := by
  have hh := ((eff_limit d).const_mul (relief d)).eventually_const_lt
    (show 1-a < relief d*1 by simpa)
  have he := (((eff_limit d).pow l).const_mul ((1-waste d^l)^2)).eventually_const_lt
    (show 1-ε < (1-waste d^l)^2*1^l by simpa)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 7).and ((eventually_ge_atTop K).and (hh.and he)))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes N
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hN p hp
  obtain ⟨s,hs,hf,hr⟩ := panels hd h₃ hprime ha h₅
  exact ⟨s,h₄.trans hs,hf,by rw [hr]; exact h₆⟩

structure Tile (a ε : ℝ) where
  L : ℕ
  S : Finset ℕ
  U : ℕ
  Lpos : 0 < L
  Upos : 0 < U
  size : S ⊆ range L
  all : ∀ n, (wide L S n).card ≤ U
  special : ∀ i ∈ S, ∀ c ≤ 1, ((wide L S (2*i+c)).card:ℝ) ≤ a*U
  mass : 1-ε < (S.card:ℝ)^2/(L*(U:ℝ))

theorem tiles (ha : 0 < a) (he : 0 < ε) (K : ℕ) :
    ∃ s : Tile a ε, K ≤ s.U := by
  obtain ⟨d,hd,l,hl,h₁,h₂⟩ := choose_depth ha he
  obtain ⟨s,hk,hf,hh⟩ := stretch hd ha.le h₁ h₂ K
  obtain ⟨r,hL,hS,hF,hU⟩ := s.copies l
  let T := r.S \ r.F
  have hs : T ⊆ r.S := sdiff_subset
  have ht : (T.card:ℝ) = (1-waste d^l)*s.S.card^l := by
    unfold T
    rw [card_sdiff_of_subset r.bad,Nat.cast_sub (card_le_card r.bad),hS,hF,
      Nat.cast_pow,Nat.cast_pow,hf,mul_pow,sub_mul,one_mul]
  have hu : K ≤ r.U := by rw [hU]; exact hk.trans (Nat.le_self_pow hl.ne' _)
  refine ⟨⟨r.L,T,r.U,r.Lpos,r.Upos,hs.trans r.size,
    fun n => (card_le_card (r.wide_mono hs n)).trans (r.all n),?_,?_⟩,hu⟩
  · intro i hi c hc
    exact (Nat.cast_le.mpr (card_le_card (r.wide_mono hs _))).trans
      (r.special i (hs hi) (mem_sdiff.mp hi).2 c hc)
  rw [ht,hL,hU,Nat.cast_pow,Nat.cast_pow,← mul_pow,mul_pow (1-waste d^l),
    pow_right_comm _ l, mul_div_assoc,← div_pow]
  exact hh

end Erdos749.Moment.Prism
