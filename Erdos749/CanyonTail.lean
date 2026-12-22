import Erdos749.CanyonAxis

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

/-- Control just the old partner; no part of its coding or layout is needed. -/
structure Resident (m B : ℕ) (Y : Finset ℕ) : Prop where
  sits : Sits (4^m) Y
  cap : Calm (2*4^m) Y Y B

variable {Y : Finset ℕ} [NeZero P]

def wanted (P z y : ℕ) : ZMod P := (z : ZMod P)-y
def left (X : Finset (ZMod P)) (Y : Finset ℕ) (z : ℕ) := hits Y (wanted P z) X

omit [NeZero P] in
lemma left_size (X : Finset (ZMod P)) (Y : Finset ℕ) (z : ℕ) :
    left X Y z = (#{y ∈ Y | wanted P z y ∈ X} : ℝ) := by
  unfold left hits
  rw [tick_sum]
  congr 2
  ext; simp

omit [NeZero P] in
lemma left_le (X : Finset (ZMod P)) (Y : Finset ℕ) (z : ℕ) :
    left X Y z ≤ (Y.card : ℝ) := by
  rw [left_size]
  exact_mod_cast card_filter_le ..

lemma Resident.lines (h : Resident m B Y) (hp : 4^a ≤ P) (z : ℕ) (x : ZMod P) :
    (Trellis.cell Y (wanted P z) x).card ^ 2 ≤ B * (2 * 4^(m-a)) := by
  let L := Trellis.cell Y (wanted P z) x
  let F (d : ℕ × ℕ) := (d.1+d.2)/P
  let Q := range (2 * 4^(m-a))
  have sub (y) (hy : y ∈ L) : y ∈ Y := (mem_cell.mp hy).1
  have eq (y u) (hy : y ∈ L) (hu : u ∈ L) : y ≡ u [MOD P] := by
    have hh := (mem_cell.mp hy).2.trans (mem_cell.mp hu).2.symm
    exact (ZMod.natCast_eq_natCast_iff ..).mp (sub_right_inj.mp hh)
  have he (d) (hd : d ∈ L ×ˢ L) : F d ∈ Q := by
    have ht : 4^m ≤ 4^(m-a) * P := calc
      _ ≤ 4^(m-a+a) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ hp
    obtain ⟨hl,hr⟩ := mem_product.mp hd
    have := h.sits _ (sub _ hl)
    have := h.sits _ (sub _ hr)
    unfold Q F
    rw [mem_range,Nat.div_lt_iff_lt_mul (NeZero.pos P),mul_assoc]
    omega
  have hh (t) : ((L ×ˢ L).filter (fun x => F x = t)).card ≤ B := by
    by_cases hn : ((L ×ˢ L).filter (fun x => F x = t)).Nonempty
    · obtain ⟨u,hu⟩ := hn
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      obtain ⟨hl,hr⟩ := mem_product.mp hu
      apply le_trans _ (h.cap (u.1+u.2))
      apply card_le_card
      intro v hv
      obtain ⟨hv,hf⟩ := mem_filter.mp hv
      obtain ⟨ha,hb⟩ := mem_product.mp hv
      apply receipts_mem.mpr
      refine ⟨⟨sub _ ha,sub _ hb⟩,?_⟩
      have hh := (eq _ _ ha hl).add (eq _ _ hb hr)
      have hd : v.1+v.2 = u.1+u.2 := by
        unfold Nat.ModEq at hh
        have hq := hf.trans he.symm
        unfold F at hq
        rw [← Nat.mod_add_div (v.1+v.2) P,hh,hq,Nat.mod_add_div]
      rw [hd]
    · simp [not_nonempty_iff_eq_empty.mp hn]
  have hc := card_le_mul_card_image_of_maps_to he B (fun t _ => hh t)
  unfold Q at hc
  rw [card_product,card_range] at hc
  simpa only [sq] using hc

lemma Resident.fiber (h : Resident m B Y) (hp : 4^a ≤ P) (z : ℕ) (x : ZMod P) :
    (Trellis.cell Y (wanted P z) x).card ≤ (B+1)*2^(m-a) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,← pow_mul,mul_comm (m-a),pow_mul]
  exact (h.lines hp z x).trans (by rw [← mul_assoc]
                                   exact Nat.mul_le_mul_right _ (by nlinarith))

omit [NeZero P] in
lemma Resident.late (h : Resident m B Y) (hp : 4^m ≤ P) (z : ℕ) (x : ZMod P) :
    (Trellis.cell Y (wanted P z) x).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu,he⟩ := mem_cell.mp hu
  obtain ⟨hv,hf⟩ := mem_cell.mp hv
  exact ((ZMod.natCast_eq_natCast_iff ..).mp (sub_right_inj.mp (he.trans hf.symm))).eq_of_lt_of_lt
    ((h.sits _ hu).trans_le hp) ((h.sits _ hv).trans_le hp)

end Erdos749.Canyon
