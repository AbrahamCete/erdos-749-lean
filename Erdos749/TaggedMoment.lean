import Erdos749.TaggedShift

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

/-! The fibre moment bound is uniform in the shell indices.
It is for the full, unthinned pool, with all tag words present. -/

lemma flip_sum {α β : Type} (A : Finset α) (B : Finset β)
    (F : α → Finset β) (G : β → Finset α)
    (ha : ∀ a ∈ A, F a ⊆ B) (hb : ∀ b ∈ B, G b ⊆ A)
    (hm : ∀ a ∈ A, ∀ b ∈ B, b ∈ F a ↔ a ∈ G b) (w : α → ℕ) :
    (∑ a ∈ A, (F a).card * w a) = ∑ b ∈ B, ∑ a ∈ G b, w a := by
  classical
  calc
    _ = ∑ a ∈ A, ∑ b ∈ B, if b ∈ F a then w a else 0 := by
      refine sum_congr rfl fun a h => ?_
      rw [← sum_filter,show B.filter (· ∈ F a) = F a from by
        ext b; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hb => ha _ h hb]
      simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b h => ?_
      rw [← sum_filter]
      suffices he : A.filter (fun a => b ∈ F a) = G b by rw [he]
      ext a
      rw [mem_filter]
      exact ⟨fun ⟨hx,hy⟩ => (hm _ hx _ h).mp hy,fun hy =>
        ⟨hb b h hy,(hm _ (hb b h hy) _ h).mpr hy⟩⟩

variable (s : Scheme) {k l N j : ℕ} {u : s.Link k l}

def cost := 12*2^(s.e+s.t) + s.modulus^(s.modulus^s.g)

lemma fresh_total (hl : l ≤ k) (hN : k ≤ N) (h : s.Active k l)
    (hu : u ∈ s.links k l) (f : Fin j → s.Link k l) :
    (∑ w ∈ s.rows N u f, ((s.fibre (s.extend w) u).filter (s.Separate u f)).card) ≤
      12*2^(s.e+s.t) * (s.rows N u f).card := by
  let B := (s.mates u).filter (s.Separate u f)
  let F := fun w : s.Draw N => (s.fibre (s.extend w) u).filter (s.Separate u f)
  have he := flip_sum (s.rows N u f) B F (s.accept N u f)
    (fun w _ v hv => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩)
    (fun _ _ => filter_subset _ _)
    (fun w hw v hv => by simp only [F,accept,mem_filter,hw,(mem_filter.mp hv).2,
      and_true,true_and]) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at he
  rw [he]
  apply le_of_mul_le_mul_right _ (pow_pos s.p_pos (k-l))
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _v ∈ B, (s.rows N u f).card :=
      sum_le_sum fun _ hv => s.separate_count hN (mem_filter.mp hv).2
    _ ≤ (s.mates u).card * (s.rows N u f).card := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)
    _ ≤ _ := by
      have hh := Nat.mul_le_mul_right (s.rows N u f).card
        ((s.mates_card h hu).trans (s.uniform_cost hl h))
      exact hh.trans (le_of_eq (by ring))

lemma extend_total (hl : l ≤ k) (hN : k ≤ N) (h : s.Active k l)
    (hu : u ∈ s.links k l) (f : Fin j → s.Link k l) (hj : j ≤ s.g) :
    (∑ w ∈ s.rows N u f, (s.fibre (s.extend w) u).card) ≤ s.cost * (s.rows N u f).card := by
  unfold cost
  rw [add_mul]
  conv_lhs =>
    arg 2; ext w
    rw [← card_filter_add_card_filter_not (s.Separate u f)]
  rw [sum_add_distrib]
  apply Nat.add_le_add (s.fresh_total hl hN h hu f)
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun w _ => (s.dependent_count (s.extend w) u f).trans
    (Nat.pow_le_pow_right s.p_pos (Nat.pow_le_pow_right s.p_pos hj))

def tuples {α : Type} (A : Finset α) (j : ℕ) : Finset (Fin j → α) :=
  Fintype.piFinset (fun _ => A)

lemma tuples_card {α : Type} (A : Finset α) (j : ℕ) : (tuples A j).card = A.card^j := by
  simp [tuples,Fintype.card_piFinset]

lemma tuples_mem {α : Type} {A : Finset α} {f : Fin j → α} :
    f ∈ tuples A j ↔ ∀ i, f i ∈ A := Fintype.mem_piFinset

lemma sum_rows (u : s.Link k l) (j : ℕ) (w : s.Draw N → ℕ) :
    (∑ r : s.Draw N, (s.fibre (s.extend r) u).card^j * w r) =
      ∑ f ∈ tuples (s.mates u) j, ∑ r ∈ s.rows N u f, w r := by
  simpa only [tuples_card] using flip_sum univ (tuples (s.mates u) j)
    (fun r : s.Draw N => tuples (s.fibre (s.extend r) u) j) (s.rows N u)
    (fun _ _ _ hf => tuples_mem.mpr fun i => (mem_filter.mp (tuples_mem.mp hf i)).1)
    (fun _ _ => subset_univ _) (fun _ _ _ _ => by simp [rows,tuples_mem]) w

theorem fibre_moment (hl : l ≤ k) (hN : k ≤ N) (h : s.Active k l)
    (hu : u ∈ s.links k l) (hj : j ≤ s.g) :
    (∑ w : s.Draw N, (s.fibre (s.extend w) u).card^j) ≤
      s.cost^j * Fintype.card (s.Draw N) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₀ : j ≤ s.g := by omega
    specialize ih h₀
    simp only [pow_succ]
    rw [s.sum_rows u j (fun r : s.Draw N => (s.fibre (s.extend r) u).card)]
    calc
      _ ≤ ∑ f ∈ tuples (s.mates u) j, s.cost * (s.rows N u f).card :=
        sum_le_sum fun f _ => s.extend_total hl hN h hu f h₀
      _ = s.cost * ∑ r : s.Draw N, (s.fibre (s.extend r) u).card^j := by
        have he := s.sum_rows u j (fun _ : s.Draw N => 1)
        simp only [mul_one,sum_const,smul_eq_mul] at he
        rw [← Finset.mul_sum,he]
      _ ≤ _ := (Nat.mul_le_mul_left _ ih).trans (le_of_eq (by ring))

end Erdos749.Tagged.Scheme
