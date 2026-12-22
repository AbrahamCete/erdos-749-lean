import Erdos749.HearthStart

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
variable {V₀ : ℕ → Finset ℕ}

/-- A fixed fraction of admissible splits is enough; the lists can be
chosen adversarially and vary arbitrarily with the target. -/
def Lists (S : Set ℕ) (V₀ : ℕ → Finset ℕ) (b : ℕ) :=
  ∀ᶠ t in atTop, t ∈ S → (∀ x ∈ V₀ t, x ≤ t) ∧ t ≤ b*(V₀ t).card

def Small (S : Set ℕ) (d b : ℕ) :=
  ∀ᶠ N in atTop, (512*b*(4^d*2)*((box S N).card+1))^(2*d+1) ≤ N^d

lemma edge_eq (d n : ℕ) : edge d n = (2^n)^(2*d+1) := by
  rw [edge,← pow_mul,mul_comm n (2*d+1),pow_mul,pow_succ,pow_mul]
  rfl

lemma coins (h : (512*b*(4^d*2)*((box S (2*U)).card+1))^(2*d+1) ≤ (2*U)^d)
    (hu : U=z^(2*d+1)) : 128*b*(4^d*2)*quota S U ≤ z^d := by
  apply (Nat.pow_le_pow_iff_left (by omega : 2*d+1 ≠ 0)).mp
  have he : 512*b*(4^d*2)*((box S (2*U)).card+1) =
      2*(128*b*(4^d*2)*quota S U) := by unfold quota; ring
  have hp : (2*U)^d = 2^d * (z^d)^(2*d+1) := by
    rw [mul_pow,hu, ← pow_mul z,mul_comm (2*d+1) d, pow_mul z]
  rw [he,mul_pow,hp] at h
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 2*d+1))).trans h)
    (by positivity : 0 < 2^d)

lemma account (hb : 1 ≤ b) (hB : 1 ≤ B) (hK : 128*b*B*K ≤ z^d)
    (hu : U=z^(2*d+1)) (hw : U ≤ b*B*L) :
    K*z ≤ U ∧ 32*z*K^2 ≤ L ∧ 128*K*U ≤ L*z^d := by
  have hx : U=z*(z^d)^2 := by rw [hu,pow_succ',mul_comm 2 d,pow_mul]
  have hk : K ≤ z^d := (Nat.le_mul_of_pos_left K (by positivity)).trans hK
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm,hx]
    exact Nat.mul_le_mul_left _ (hk.trans (Nat.le_pow (by decide)))
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < b*B)
    apply le_trans _ hw
    rw [hx,sq,sq]
    calc
      _ = z*((32*b*B*K)*K) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((by
        nlinarith [Nat.zero_le (b*B*K)] : 32*b*B*K ≤ 128*b*B*K).trans hK) hk)
  · apply (Nat.mul_le_mul_left _ hw).trans
    rw [show 128*K*(b*B*L) = L*(128*b*B*K) by ring]
    exact Nat.mul_le_mul_left _ hK

theorem Small.ample (hs : Small S d b) (hb : 1 ≤ b) (hl : Lists S V₀ b) :
    Ample S V₀ d := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp hs
  obtain ⟨L,hl⟩ := eventually_atTop.mp hl
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop L] with n hn hn'
  let M := edge d n
  let U := edge d (n+1)
  have h₁ : n < M := edge_above ..
  have h₂ : n+1 < U := edge_above ..
  have hK := coins (b:=b) (S:=S) (U:=U) (d:=d) (ht _ (by omega)) (edge_eq d (n+1))
  have ha {L : ℕ} := account (L:=L) hb (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 4^d*2) hK (edge_eq d (n+1))
  refine ⟨?_,?_⟩
  · have hh := (ha (L:=U) (Nat.le_mul_of_pos_left U (by positivity))).1
    exact (Nat.mul_le_mul_right _ (by unfold quota; omega : (box S (2*U)).card ≤ quota S U)).trans hh
  · intro t hts hm _
    obtain ⟨hv,ht⟩ := hl t (by change M ≤ t at hm; omega) hts
    refine ⟨hv,(ha (L:=(V₀ t).card) ?_).2⟩
    rw [edge_succ,mul_comm b (4^d*2),mul_assoc (4^d*2) b]
    exact Nat.mul_le_mul_left _ (hm.trans ht)

end Erdos749.Hearth
