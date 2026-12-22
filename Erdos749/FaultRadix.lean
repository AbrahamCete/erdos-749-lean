import Erdos749.FaultFee

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {P X Y : Finset ℕ} {f g : ℕ → ℕ} {W : Tower F}

/-- Reveal the low base-four positions, hiding 2^i high positions. -/
def low (hF : F ⊆ range (4^n)) : Tower F where
  read := fun i x => x % 4^(n-2^i)
  hide i := by
    let a := 4^(n-2^i)
    refine ⟨(range (4^(2^i))).image (fun j => a*j),?_,
      card_image_le.trans_eq (card_range _)⟩
    intro x hx
    have hu : x < 4^(2^i)*a :=
      (mem_range.mp (hF hx)).trans_le (by
        unfold a;rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega))
    have hm := Nat.mod_add_div x a
    refine ⟨Nat.mod_le _ _,mem_image.mpr ⟨x/a,mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (by unfold a;positivity)).mpr hu),?_⟩⟩
    change a*(x/a) = x-x%a
    omega
  link := by
    intro i j hj x y _ _ hh
    have hd : 4^(n-2^i) ∣ 4^(n-2^j) := pow_dvd_pow _ (Nat.sub_le_sub_left
      (Nat.pow_le_pow_right (by decide) hj) _)
    change x % 4^(n-2^j) = y % 4^(n-2^j) at hh
    exact (Nat.mod_mod_of_dvd _ hd).symm.trans
      ((congrArg (· % 4^(n-2^i)) hh).trans (Nat.mod_mod_of_dvd _ hd))

/-- The opposite order is allowed, as are mixed orders in Tower. -/
def high (F : Finset ℕ) : Tower F where
  read := fun i x => x - x%4^(2^i)
  hide i := by
    refine ⟨range (4^(2^i)),?_,(card_range _).le⟩
    intro x _
    refine ⟨Nat.sub_le ..,mem_range.mpr ?_⟩
    rw [Nat.sub_sub_self (Nat.mod_le ..)]
    exact Nat.mod_lt _ (by positivity)
  link := by
    intro i j hj x y _ _ hh
    let a := 4^(2^j)
    let b := 4^(2^i)
    have hd : a ∣ b := pow_dvd_pow _ (Nat.pow_le_pow_right (by decide) hj)
    have he (z : ℕ) : z-z%b = z-z%a - (z-z%a)%b := by
      have h₁ : z%a = z%b%a := (Nat.mod_mod_of_dvd _ hd).symm
      have h₂ : z%b-z%a < b := (Nat.sub_le ..).trans_lt (Nat.mod_lt _ (by unfold b;positivity))
      have h₃ : z%a ≤ z%b := h₁.le.trans (Nat.mod_le ..)
      have h₄ : z-z%a = z%b-z%a + b*(z/b) := by have := Nat.mod_add_div z b;omega
      rw [h₄,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₂]
      omega
    change x-x%a = y-y%a at hh
    exact (he x).trans (by rw [hh,← he y])

def residues (F : Finset ℕ) (u : ℕ) := F.image fun x => x % 4^u

lemma low_labels (hF : F ⊆ range (4^n)) (i : ℕ) :
    labels (low hF) i = residues F (n-2^i) := rfl

theorem radix_power (h : height F ≤ C) (hF : F ⊆ range (4^n)) (hn : 2^depth C ≤ n)
    (hp : ∀ i, 2^i ≤ n → (residues F (n-2^i)).card ≤ D*2^(n-2^i)) :
    2^(n/2^depth C)*F.card ≤ D*2^n :=
  power h hn (W:=low hF) hp

end Erdos749.Fault
