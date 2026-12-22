import Erdos749.BasinGauges

/-! Even after summing over the catalogue, a few dozen initial
precision lengths give an exponential discount on occupations. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

variable {M q a h : ℕ} {T U : Finset ℕ} {A : Finset (ZMod R)}
    {V : Key e R} {σ : ℕ → ZMod R} {S : WordSet (Tags e)} {D : Production e R c}


lemma reduce (he : 2048 ≤ e) (hk : 101*scale e ≤ 2*k+2)
    (hx : d = scale e+r) (hy : 62*amp e ≤ r+u)
    (hr : 2^r ≤ 2*q) (hu : 2^u ≤ 2*m)
    (ht : t * (q*m) ≤ 2^(122*e+d/2+1) *
      (340*2^(amp e+8)*(8192*amp e*2^(u/2))*2^(50*scale e+e+1))) :
    t*2^(4*amp e) ≤ 2^k := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (r+u))
  rw [mul_right_comm t,← pow_add]
  have hh : t*2^(r+u) ≤ 2^(124*e+d/2+amp e+u/2+50*scale e+34) := by
    calc
      _ ≤ t*(2*q*(2*m)) := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hr hu)
      _ = 4*(t*(q*m)) := by ring
      _ ≤ _ := by
        apply le_trans (Nat.mul_le_mul_left _ ht)
        exact Power.mul (le_refl (2^2))
          (Power.mul le_rfl (Power.mul
            (Power.mul (Power.mul (show 340 ≤ 2^9 by decide) le_rfl le_rfl)
              (Power.mul (Power.mul (le_refl (2^13)) (le_refl (2^e)) le_rfl)
                le_rfl le_rfl) le_rfl) le_rfl le_rfl) le_rfl) (by omega)
  have := Key.delay_floor he
  exact Power.mul hh le_rfl (by omega)

lemma scene_calm [Fact R.Prime] (h : mature e c) (o : Opening e s P D.dawn m k)
    (ht : 2^(s+64*amp e) ≤ t) (hi : i < D.N) (hv : v ∈ (D.row i).levels) :
    #(board (D.scene i v) P D.dawn t)*2^(4*amp e) ≤ 2^k := by
  let T := board (D.scene i v) P D.dawn t
  rcases T.eq_empty_or_nonempty with h₀|⟨x,hx⟩
  · rw [show board _ _ _ _ = ∅ from h₀]; simp
  have hh := D.G.mono (Nat.zero_le _) hi.le
  rw [D.G.first] at hh
  refine reduce (d:=(D.row i).B.height) D.G.start (scale_min o) ?_
    (advances o ht hi hv hx) (D.G.size (Nat.zero_le _) hi.le)
    (span_ge (D.row i).W.pos _) ?_
  · rw [D.old hi,Arc.rise,D.G.first,Nat.add_sub_of_le hh]
  have hM : (D.G.B 0).n * D.G.ratio 0 i = (D.row i).B.n := by
    rw [D.old hi]; exact D.G.multiply (Nat.zero_le _) hi.le
  have hC : (D.row i).C.n ≤ tierMax e := by
    rw [D.new hi]; exact D.G.upper hi
  have hw (y : ℕ) (hy : y ∈ T) : t/P-3*D.dawn ≤ y ∧
      y < t/P-3*D.dawn+(D.G.B 0).n*R*2^(amp e+8) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_inter.mp hy).2
    have := width D
    omega
  have hh := shell_count (D.draw _ hi) D.ballast (D.G.ratio_pos (Nat.zero_le _) hi.le)
    hM hC (Key.slot hv) hw (σ:=D.F i) inter_subset_left
  exact hh.trans (Nat.mul_le_mul (base_size _) (Nat.mul_le_mul_left _ (shade h D)))

lemma combine {α : Type} {L : Finset α} {B : α → Finset ℕ}
    (hL : #L ≤ 2^u) (hz : r+u ≤ w)
    (h : ∀ i ∈ L, #(board (B i) P K t)*2^w ≤ 2^k) :
    #(board (L.biUnion B) P K t)*2^r ≤ 2^k := by
  let F (i : α) := board (B i) P K t
  have hh : board (L.biUnion B) P K t ⊆ L.biUnion F := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_inter.mp hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hx,hu⟩⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos u)
  rw [mul_assoc,← pow_add,mul_comm (2^k)]
  calc
    _ ≤ (∑ i ∈ L, #(F i)) * 2^w :=
      Nat.mul_le_mul ((card_le_card hh).trans card_biUnion_le) (Nat.pow_le_pow_right (by decide) hz)
    _ = ∑ i ∈ L, #(F i)*2^w := sum_mul ..
    _ ≤ ∑ _ ∈ L, 2^k := sum_le_sum h
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hL

theorem template [Fact R.Prime] (h : mature e c) (D : Production e R c) : flatTemplate D := by
  intro s P m k _ o t _ ht
  have he := D.G.start
  have := Key.delay_floor he
  refine combine (by rw [card_range]; exact D.G.steps)
    (show amp e+(497*e+1) ≤ 2*amp e by omega) ?_
  intro i hi
  have hi := mem_range.mp hi
  have hl : #(D.row i).levels ≤ 2^(507*e) := by
    rw [Key.levels,Nat.card_Ico,Nat.add_sub_cancel]
    exact (D.row i).step.max
  exact combine hl (show 2*amp e+507*e ≤ 4*amp e by omega)
    (fun _ hv => scene_calm h o ht hi hv)

/-- Retain primality of the auxiliary modulus when choosing the production. -/
theorem supplied : ∀ᶠ e in atTop, supply e := by
  obtain ⟨c,hc,h⟩ := Sound.ballast
  filter_upwards [eventually_ge_atTop (4*Key.debt c + 2048)] with e he
  have hm : mature e c := le_trans (by omega : Key.debt c ≤ e/4) Nat.lt_two_pow_self.le
  obtain ⟨G⟩ := walking (show 2048 ≤ e by omega)
  obtain ⟨R,_,A,hA⟩ := h e (by omega)
  let g := hA.guard G
  obtain ⟨S,hs⟩ := g.sample
  have hh (i : ℕ) (hi : i < G.N) : (g.row i).Drawn S := by
    rw [g.row_ok hi]; exact hs i hi
  obtain ⟨F,hF⟩ := g.spend hA hc hm.accepted hh le_rfl
  exact ⟨R,c,hm,⟨G,g,A,S,F,hA,hh,hF⟩,template hm _⟩

theorem renewable : ∃ c, ∀ᶠ e in atTop, step c e := can_pass supplied

end Erdos749.Basin
