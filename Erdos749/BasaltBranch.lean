import Erdos749.BasaltBin

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

variable {p : ℕ → ℕ}

lemma squeeze (hc : F.card ≤ 2^b*G.card)
    (hl : (G.image p).card*2^j ≤ F.card)
    (hj : b < j) : 2*(G.image p).card ≤ G.card := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^b by positivity)
  rw [← mul_assoc,← pow_succ,mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)).trans (hl.trans hc)

lemma gain {Z : Finset ℕ} (hg : G.Nonempty) (hf : F.card ≤ 2^b*G.card)
    (hl : (G.image p).card*2^j ≤ F.card) (hs : S.card ≤ 2^k)
    (ha : G.card^2 ≤ 8*(G.image p).card*S.card*Z.card) (hj : j ≤ k) :
    F.card ≤ 2^(k+2*b+3-j)*Z.card := by
  have hn := card_pos.mpr hg
  have hh : G.card*2^j ≤ 2^(k+b+3)*Z.card := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [← mul_assoc,← pow_two]
    calc
      _ ≤ 8*(G.image p).card*S.card*Z.card*2^j := Nat.mul_le_mul_right _ ha
      _ = 8*((G.image p).card*2^j)*S.card*Z.card := by ring
      _ ≤ 8*(2^b*G.card)*2^k*Z.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hl.trans hf)) hs)
      _ = _ := by rw [pow_add,pow_add];ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^j by positivity)
  refine (Nat.mul_le_mul_left _ hf).trans ?_
  rw [mul_left_comm _ (2^b),mul_comm (2^j) G.card,← mul_assoc (2^j),← pow_add,
    Nat.add_sub_of_le (by omega : j ≤ k+2*b+3)]
  exact (Nat.mul_le_mul_left _ hh).trans_eq (by
    rw [← mul_assoc,← pow_add]; ring_nf)

theorem branch (h : Stencil F p S) (hw : 0 < w) (hu : w ≤ 4) (hs : S.card ≤ 2^(w*2^a))
    (hf : G ⊆ F) (hg : G.Nonempty) (hc : F.card ≤ 2^b*G.card) :
    ∃ U δ b', U ⊆ G ∧ U.Nonempty ∧ F.card ≤ 2^b'*U.card ∧
      2^δ * height U ≤ height G ∧
      ∀ x ∈ U, score F p x + b' ≤ 2*b+2*a+9+δ*w*2^a := by
  obtain ⟨j,hj,V,hv,hn,hh,he,hl⟩ := bins h hw hu hs hf hg
  have h₀ : F.card ≤ 2^(b+(a+3))*V.card := by
    rw [pow_add,mul_assoc]
    exact hc.trans (Nat.mul_le_mul_left _ hh)
  by_cases hb : j ≤ b+(a+3)
  · refine ⟨V,0,b+(a+3),hv,hn,h₀,by simpa using height_mono hv,?_⟩
    intro x hx;rw [he x hx];omega
  · have hh' := squeeze h₀ hl (by omega)
    obtain ⟨U,d,hu,_,fr,_,ha⟩ := chisel hn (h.subset (hv.trans hf)) hh'
    refine ⟨U,1,_,fr.left.trans hv,hu,gain hn h₀ hl hs ha hj,
      by simpa using fr.height.trans (height_mono hv),?_⟩
    intro x hx
    rw [he x (fr.left hx),one_mul]
    omega

end Erdos749.Basalt
