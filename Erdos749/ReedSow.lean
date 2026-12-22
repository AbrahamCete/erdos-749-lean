import Erdos749.ReedLayer

/-! The inverse map erases a prime from the active band only.
Older primes do not contribute a factorial loss. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

lemma push_sum {α β : Type*} [DecidableEq β] (F : α → β) (g : β → ℝ) (s : Finset α)
    (t : Finset β) (k : ℕ) (hm : ∀ i ∈ s, F i ∈ t) (hn : ∀ y ∈ t, 0 ≤ g y)
    (hc : ∀ y ∈ t, #(s.filter fun x => F x = y) ≤ k) :
    ∑ i ∈ s, g (F i) ≤ k * ∑ y ∈ t, g y := by
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun y hy => ?_
  refine (sum_le_card_nsmul _ _ (g y) fun i hi => le_of_eq
    (congrArg g (mem_filter.mp hi).2)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc y hy)) (hn y hy)

abbrev Tip := Σ _ : Twin, Word

def takeTip (v : Tip) : Twin := sow v.1 v.2

def unsow (y : Twin) (p : Word) : Twin := (y.1.erase p, y.2)

variable {B : Bed} {j k c : ℕ} {x y : Twin} {p : Word} {L : Finset Twin}

lemma recover (hp : p ∈ offers B j x) : unsow (sow x p) p = x := by
  simp [unsow,sow,(open_offer hp).1]

lemma tip_fiber (h : Layer B j k c y) (L : Finset Twin) :
    #((L.sigma (offers B j)).filter fun v => takeTip v = y) ≤ k := by
  rw [← h.left.active]
  refine card_le_card_of_injOn Sigma.snd ?_ ?_
  · rintro ⟨x,p⟩ hv
    obtain ⟨hm,rfl⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_insert_self ..,(open_offer (mem_sigma.mp hm).2).2⟩
  · rintro ⟨x,p⟩ hv ⟨x',q⟩ hw (hpq : p = q)
    subst q
    obtain ⟨hm,he⟩ := mem_filter.mp hv
    obtain ⟨hn,he'⟩ := mem_filter.mp hw
    have hh : x = x' := (recover (mem_sigma.mp hm).2).symm.trans
      ((congrArg (fun t => unsow t p) (he.trans he'.symm)).trans (recover (mem_sigma.mp hn).2))
    rw [hh]

def worth (x : Twin) : ℝ := 1 / 2^(weight x.1 + weight x.2)
def mass (L : Finset Twin) := ∑ x ∈ L, worth x

lemma worth_pos (x : Twin) : 0 < worth x := by unfold worth; positivity
lemma mass_pos (L : Finset Twin) : 0 ≤ mass L := sum_nonneg fun x _ => (worth_pos x).le

lemma worth_sow (hp : p ∈ offers B j x) : worth (sow x p) = credit p * worth x := by
  simp only [worth,sow,credit,weight,sum_insert (open_offer hp).1,add_assoc,pow_add]
  ring

theorem sow_many (hB : Clean B) (hL : ∀ x ∈ L, Layer B j k c x)
    (hk : k ≤ 488) (hc : c ≤ 488) :
    ∃ M : Finset Twin, (∀ y ∈ M, Layer B j (k+1) c y) ∧
      690 * mass L ≤ ((k : ℝ) + 1) * mass M := by
  let T := L.sigma (offers B j)
  let M := T.image takeTip
  have hh (y) (hy : y ∈ M) : Layer B j (k+1) c y := by
    obtain ⟨⟨x,p⟩,hm,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hp⟩ := mem_sigma.mp hm
    exact (hL _ hx).expand hp
  refine ⟨M,hh,?_⟩
  have hi := push_sum takeTip worth T M (k+1) (fun _ hz => mem_image_of_mem _ hz)
    (fun z _ => (worth_pos z).le) fun z hz => tip_fiber (hh z hz) L
  rw [Nat.cast_add,Nat.cast_one] at hi
  refine le_trans ?_ hi
  unfold T mass
  rw [mul_sum,sum_sigma]
  refine sum_le_sum fun x hx => ?_
  have hd : 690 ≤ ∑ p ∈ offers B j x, credit p :=
    enough hB (cutoff_large j) ((hL x hx).few hk hc)
  refine (mul_le_mul_of_nonneg_right hd (worth_pos x).le).trans (le_of_eq ?_)
  rw [sum_mul]
  exact sum_congr rfl fun _ hp => (worth_sow hp).symm

end Erdos749.Reed
