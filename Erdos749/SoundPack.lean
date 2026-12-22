import Erdos749.SoundArrows

/-! Vertices may come from different layers. Only one tilt is used for
a distant contact; the matching and fork tilts separate at short range. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

open Draw Real
variable {V : Type*} {D : Draw V} {A : Arrows V} {T : Finset V}
    {d a b k : ℕ} {p : ℝ}

theorem Plain.clear (h : Plain T d A) (ht : T ⊆ D.pool)
    (hk : 0 < k) (hm : (4:ℝ)^k * charge D A ≤ a)
    (b : ℕ) :
    Safe D (fun S => #(occupied A S) ≤ 2 * ((b+a)/k * 2 * (2*d))) (exp (-b)) := by
  have he := (mul_le_mul_of_nonneg_left (h.mass D) (by positivity : 0 ≤ (4:ℝ)^k)).trans hm
  have hs := Safe.chips (G:=net A) (U:=id)
    (fun e ha => (h.fair.inside e ha).trans ht) hk he b
  apply hs.weaken
  intro S _ hv
  obtain ⟨J,hj,hjs,hq⟩ := sweep h.fair S
  have hx : #J ≤ (b+a)/k := (Nat.le_div_iff_mul_le hk).mpr (by
    rw [mul_comm]; exact hv _ hj hjs)
  exact (run_net _ _).trans (Nat.mul_le_mul_left _
    (hq.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx))))

lemma mass_triples {G : Net V} (h : Fair T d G) (hp : ∀ x ∈ T, D.p x ≤ p)
    (hn : 0 ≤ p) :
    D.mass (forks G T) id ≤ ↑(#T * (d*d)) * p^3 := by
  calc
    _ ≤ ∑ _ ∈ forks G T, p^3 := by
      apply sum_le_sum
      intro e he
      simp only [id_eq,chance]
      rw [← (mem_forks.mp he).2,← prod_const]
      exact prod_le_prod₀ (fun _ _ => D.pos _) fun x hx =>
        hp x (forks_inside h.inside he hx)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
      exact forks_bound h.sparse

theorem Plain.close (h : Plain T d A) (ht : T ⊆ D.pool)
    (hk : 0 < k) (hm : 4 * charge D A ≤ a)
    (hp : ∀ x ∈ T, D.p x ≤ p) (hn : 0 ≤ p)
    (hf : (4:ℝ)^k * (↑(#T * ((2*d)*(2*d))) * p^3) ≤ 1) (b : ℕ) :
    Safe D (fun S => #(occupied A S) ≤ 2 * (b+a + (b+1)/k * 3 * (2*d)))
      (exp (-b) + exp (-b)) := by
  have he : (4:ℝ)^1 * D.mass (net A) id ≤ a := by
    rw [pow_one]
    exact (mul_le_mul_of_nonneg_left (h.mass D) (by norm_num)).trans hm
  have hs := Safe.chips (G:=net A) (U:=id)
    (fun e ha => (h.fair.inside e ha).trans ht) one_pos he b
  have hw : (4:ℝ)^k * D.mass (forks (net A) T) id ≤ (↑(1:ℕ) : ℝ) := by
    rw [Nat.cast_one]
    exact (mul_le_mul_of_nonneg_left (mass_triples h.fair hp hn)
      (by positivity)).trans hf
  have hj := Safe.chips (G:=forks (net A) T) (U:=id)
    (fun _ hh => (forks_inside h.fair.inside hh).trans ht) hk hw b
  apply (hs.both hj).weaken
  intro S _ hv
  obtain ⟨J,hJ,hj',M,hM,hm',hq⟩ := prune h.fair.inside h.fair.two h.fair.sparse S
  have hx : #J ≤ (b+1)/k := (Nat.le_div_iff_mul_le hk).mpr (by
    rw [mul_comm]; exact hv.2 _ hJ hj')
  have hy : #M ≤ b+a := by simpa using hv.1 M hM hm'
  exact (run_net _ _).trans (Nat.mul_le_mul_left _
    (hq.trans (Nat.add_le_add hy (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx)))))

end Erdos749.Sound
