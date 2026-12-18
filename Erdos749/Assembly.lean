import Erdos749.Stages
import Erdos749.Threshold

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Packets

variable {h K : ℕ}

/-!
The infinite union has uniformly bounded ordered multiplicities.
We certify the high-density endpoints *and* the successive valleys.
-/

lemma stable_box (hh : 0 < h) (K j n : ℕ) (hn : n ≤ 2*(stage hh K (j+1)).p^2) :
    box (assembly hh K) n ⊆ (stage hh K j).D := by
  intro a ha
  obtain ⟨hl,hm⟩ := mem_box.mp ha
  exact stabilize hh K j hm (hl.trans_le hn)

theorem assembly_cap (hh : 0 < h) (K n : ℕ) :
    sumRep (assembly hh K) n ≤ cap (degree h) K := by
  have hn : n+1 ≤ 2*(stage hh K (n+1)).p^2 := by
    have hl : n+1 ≤ (stage hh K (n+1)).p := (prime_mono hh K).id_le _
    nlinarith
  have hs := stable_box hh K n (n+1) hn
  have hm := (ways_mono hs hs n).trans ((stage hh K n).bound n)
  have he : ways (box (assembly hh K) (n+1)) (box (assembly hh K) (n+1)) n =
      sumRep (assembly hh K) n := Nat.cast_injective (R := ℝ)
    (reps_eq _ (Nat.lt_succ_self n))
  exact he ▸ hm

lemma prefix_holes {A : Set ℕ} {D : Finset ℕ} (h : ∀ a ∈ D, a ∈ A) (N : ℕ) :
    N ≤ (holes D N).card + (box (A+A) N).card := by
  have hs : range N ∩ support D ⊆ box (A+A) N := by
    intro n hn
    obtain ⟨hr,hm⟩ := mem_inter.mp hn
    obtain ⟨a,ha,b,hb,he⟩ := mem_support.mp hm
    exact mem_box.mpr ⟨mem_range.mp hr, Set.mem_add.mpr ⟨a,h a ha,b,h b hb,he⟩⟩
  have hh := card_sdiff_add_card_inter (range N) (support D)
  rw [card_range] at hh
  exact hh.symm.le.trans (Nat.add_le_add_left (card_le_card hs) _)

lemma partial_of_holes {A : Set ℕ} {D : Finset ℕ} {M t : ℕ} (h : ∀ a ∈ D, a ∈ A)
    (hp : 0 < M) (he : (holes D ((K+6)*M)).card ≤ t*M) :
    1 - (t:ℝ)/(K+6) ≤ (A+A).partialDensity Set.univ ((K+6)*M) := by
  have hu := (prefix_holes h ((K+6)*M)).trans (Nat.add_le_add_right he _)
  have hh : (((K+6)*M:ℕ):ℝ) ≤ ((t*M:ℕ):ℝ) + preCount (A+A) ((K+6)*M) := by
    unfold preCount
    exact_mod_cast hu
  rw [partial_eq, le_div_iff₀ (by positivity : 0 < (↑((K+6)*M:ℕ):ℝ))]
  push_cast at hh ⊢
  rw [sub_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  linarith

def endpoint (hh : 0 < h) (K j : ℕ) := (stage hh K (j+1)).endpoint

theorem assembly_density (hh : 0 < h) (K j : ℕ) :
    1 - (23:ℝ)/(K+6) ≤
      (assembly hh K + assembly hh K).partialDensity Set.univ (endpoint hh K j) :=
  partial_of_holes (fun _ ha => ⟨j+1,ha⟩) (pow_pos (stage hh K (j+1)).positive _)
    (step hh K j).1.2.2.2

lemma endpoint_mono (hh : 0 < h) (K : ℕ) : StrictMono (endpoint hh K) := by
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (prime_mono hh K (Nat.succ_lt_succ hij)) (by decide : 2 ≠ 0))
    (by omega : 0 < K+6)

lemma endpoint_power (hh : 0 < h) (K j : ℕ) :
    endpoint hh K (j+1)^h ≤ 16^h * endpoint hh K j^(h+1) := by
  let x := (stage hh K (j+1)).p
  let y := (stage hh K (j+1+1)).p
  have hs : y^h ≤ 4^h*x^(h+1) := (step hh K (j+1)).2
  change ((K+6)*y^2)^h ≤ 16^h * ((K+6)*x^2)^(h+1)
  calc
    _ = (K+6)^h * (y^h)^2 := by rw [mul_pow]; ring
    _ ≤ (K+6)^h * (4^h*x^(h+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = 16^h * (K+6)^h * (x^2)^(h+1) := by
      rw [show (16:ℕ)^h = (4^h)^2 by rw [← pow_mul, mul_comm h, pow_mul]; rfl]
      ring
    _ ≤ 16^h * (K+6)^(h+1) * (x^2)^(h+1) := by
      gcongr
      · omega
    _ = _ := by rw [mul_pow (K+6) (x^2)]; ring

lemma next_exceeds (hh : 0 < h) (K B : ℕ) {j : ℕ} (hj : B^h < j) :
    B * (stage hh K j).p < (stage hh K (j+1)).p := by
  let x := (stage hh K j).p
  let y := (stage hh K (j+1)).p
  have hb : B^h < x := hj.trans_le ((prime_mono hh K).id_le j)
  have he : x^(h+1) < y^h := (step hh K j).1.2.2.1
  have hx : 0 < x := (stage hh K j).positive
  by_contra! hle
  have hu := Nat.pow_le_pow_left (show y ≤ B*x from hle) h
  have hg := Nat.mul_lt_mul_of_pos_right hb (show 0 < x^h by positivity)
  rw [mul_pow] at hu
  rw [pow_succ] at he
  linarith only [he,hu,hg]

theorem assembly_zero (hh : 0 < h) (K : ℕ) :
    (assembly hh K + assembly hh K).lowerDensity = 0 := by
  let A := assembly hh K
  refine le_antisymm ?_ (lower_nn _)
  by_contra! hd
  have hc : GlobalCap A (cap (degree h) K) := fun n => Nat.cast_le.mpr (assembly_cap hh K n)
  obtain ⟨d,hp,ht⟩ : ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, d*√(n:ℝ) ≤ preCount A n := by
    have hg : 0 < growth A := (Real.sqrt_pos.mpr (half_pos hd)).trans_le
      (growth_of_lower_density hc (half_lt_self hd) (half_pos hd).le)
    exact ⟨_,half_pos hg,growth_eventual (half_lt_self hg)⟩
  obtain ⟨B,hB⟩ := exists_nat_gt (4*(K:ℝ)/d)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ht
  let j := B^h + 1 + T
  let X := stage hh K j
  let q := (stage hh K (j+1)).p
  have hq : B*X.p < q := next_exceeds hh K B (by unfold j; omega)
  have hn : j+1 ≤ q := (prime_mono hh K).id_le _
  have hn' : T ≤ q^2 := by unfold j at hn; exact le_trans (by omega : T ≤ q) (Nat.le_self_pow (by decide) _)
  have hl := hT _ hn'
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] at hl
  have hu : preCount A (q^2) ≤ (4:ℝ)*K*X.p := by
    have hs : box A (q^2) ⊆ X.D := stable_box hh K j _ (by change q^2 ≤ 2*q^2; omega)
    unfold preCount
    exact_mod_cast (card_le_card hs).trans X.size
  have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hB)
    (Nat.cast_pos.mpr X.positive : 0 < (X.p:ℝ))
  have h₂ : (B:ℝ) * X.p < q := by exact_mod_cast hq
  linarith only [hl,hu,h₁,mul_lt_mul_of_pos_left h₂ hp]

theorem upper_along {S : Set ℕ} {a : ℝ} {M : ℕ → ℕ} (hm : StrictMono M)
    (hd : ∀ j, a ≤ S.partialDensity Set.univ (M j)) : a ≤ S.upperDensity := by
  apply le_limsup_of_le
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (partial_le_one S)))
  intro b hb
  obtain ⟨j,hj⟩ := (hm.tendsto_atTop.eventually hb).exists
  exact (hd j).trans hj

theorem power_gap (hh : 0 < h) (K : ℕ) :
    ∃ (A : Set ℕ) (M : ℕ → ℕ), StrictMono M ∧
      (∀ j, M (j+1)^h ≤ 16^h * M j^(h+1)) ∧
      (∀ j, 1-(23:ℝ)/(K+6) ≤ (A+A).partialDensity Set.univ (M j)) ∧
      (∀ n, sumRep A n ≤ (64*K+20)*(2*h+4)) ∧ (A+A).lowerDensity = 0 := by
  refine ⟨assembly hh K, endpoint hh K, endpoint_mono hh K, endpoint_power hh K,
    assembly_density hh K,?_,assembly_zero hh K⟩
  intro n
  apply (assembly_cap hh K n).trans_eq
  unfold degree cap
  ring

end Erdos749.Packets
