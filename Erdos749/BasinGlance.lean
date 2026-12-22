import Erdos749.BasinPassage

/-! Sliding occupations, not just the number of partners of a
particular earlier summand. All windows start at arbitrary integers. -/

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


lemma screen_at [Fact R.Prime] (hq : 0 < q) (hh : 0 < h)
    (hc : Nat.Coprime (M*q) h) (hm : m ≤ h)
    (hn : ((M*(q*h):ℕ) : ZMod R) ≠ 0) (hb : Flat A (M*(q*h)) (q*h))
    (τ : ZMod R) (z : ZMod h)
    (hr : ∀ i ∈ T, a ≤ i ∧ i < a+M*R*w ∧ (i:ZMod R) - τ ∈ A)
    (ht : ∀ i ∈ T, i % (M*q) = l ∧ (i:ZMod h) ∈ frame m C z U) :
    #T * (q*m) ≤ 340 * w * #U * #A := by
  have hp := (Fact.out : R.Prime).pos
  have hM : 0 < M := Nat.pos_of_ne_zero (by intro he; simp [he] at hn)
  let f (i : ℕ) := ((i-a)/(M*R), (i:ZMod h))
  have hf (i : ℕ) (hi : i ∈ T) : f i ∈ range w ×ˢ frame m C z U :=
    mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [mul_comm w]; obtain ⟨_,_,_⟩ := hr i hi; omega)),(ht i hi).2⟩
  have hs : #T * (q*h) ≤ w * #(frame m C z U) * (5 * #A) := by
    rw [← card_range w,← card_product]
    apply slices f hf
    intro W hW he
    rcases W.eq_empty_or_nonempty with hv|⟨j,hj⟩
    · simp [hv]
    refine aperture (a:=a+M*R*((j-a)/(M*R))) (Nat.mul_pos hq hh) hn hb τ ?_ ?_
    · intro i hi
      have hu : (i-a)/(M*R) = (j-a)/(M*R) := congrArg Prod.fst (he i hi j hj)
      rw [← hu]
      obtain ⟨ht,_,ha⟩ := hr i (hW hi)
      have := Nat.mul_div_le (i-a) (M*R)
      have hh := Nat.lt_mul_div_succ (i-a) (by positivity : 0 < M*R)
      rw [mul_add,mul_one] at hh
      exact ⟨by omega,by omega,ha⟩
    · intro i hi k hk
      have hg : (i:ZMod h) = (k:ZMod h) := congrArg Prod.snd (he i hi k hk)
      rw [← mul_assoc]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨(ht i (hW hi)).1.trans (ht k (hW hk)).1.symm,(ZMod.natCast_eq_natCast_iff ..).mp hg⟩
  apply Nat.le_of_mul_le_mul_right _ hh
  calc
    _ = #T * (q*h) * m := by ring
    _ ≤ w * #(frame m C z U) * (5 * #A) * m := Nat.mul_le_mul_right _ hs
    _ = (w * (5 * #A)) * (#(frame m C z U) * m) := by ring
    _ ≤ (w * (5 * #A)) * (68 * h * #U) := Nat.mul_le_mul_left _ (frame_size hm C z U)
    _ = _ := by ring

lemma base_size (B : Sound.Base e) : #B.A ≤ 2^(122*e+B.height/2+1) := by
  have hh : #B.stock ≤ 2^(B.depth+1) := by
    unfold Sound.Base.stock barn
    exact (card_filter_le _ _).trans (card_box _).le
  have hl : #(names e) ≤ 2^(122*e) := (card_le_univ _).trans (many_names e)
  apply le_trans _ (Power.mul hl hh (by unfold Sound.Base.depth; omega))
  rw [← card_product]
  exact card_le_card_of_injOn B.entry (fun i hi => mem_product.mpr ⟨B.name hi,B.kept hi⟩)
    (fun _ hi _ hj he => B.unique hi hj (congrArg Prod.fst he) (congrArg Prod.snd he))

lemma shell_count [Fact R.Prime] (hs : V.Drawn S) (hA : Ballast e R c A)
    (hq : 0 < q) (hl : M*q=V.B.n) (hc : V.C.n ≤ tierMax e)
    (slot : V.Slot u v) (hw : ∀ i ∈ T, a ≤ i ∧ i < a+M*R*w)
    (ht : T ⊆ V.shell A σ S u v) :
    #T * (q * Sound.span V.h u) ≤ #V.B.A * (340*w*(8192*amp e*2^(u/2))*#A) := by
  have he : M*(q*V.s) = V.C.n := by rw [← mul_assoc,hl,V.step.next]
  have hp : 0 < M := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hl; exact V.B.pos.ne hl)
  have hc' : (M*q).Coprime V.s := by rw [hl]; exact V.step.cop
  have hn : ((M*(q*V.s):ℕ) : ZMod R) ≠ 0 := by
    rw [he,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt V.C.pos (hc.trans_lt (beyond hA.lower))
  have hb : Flat A (M*(q*V.s)) (q*V.s) := hA.test _ _ (he.symm ▸ V.C.pos)
    (he.symm ▸ hc) (Nat.mul_pos hq V.W.positive)
    ((Nat.le_mul_of_pos_left _ hp).trans (he.le.trans hc))
  have hm (i : ℕ) (hi : i ∈ T) : i%V.B.n ∈ V.B.A := by
    obtain ⟨_,_,_,_,r⟩ := Key.receipt (ht hi)
    exact r.word
  apply slices (fun i => i%V.B.n) hm
  intro W hW hE
  rcases W.eq_empty_or_nonempty with hv|⟨j,hj⟩
  · simp [hv]
  let p := j%V.B.n
  have he' (i : ℕ) (hi : i ∈ W) : i%V.B.n=p := hE i hi j hj
  apply le_trans _ (Nat.mul_le_mul_right #A (Nat.mul_le_mul_left (340*w)
    (hs.small u slot.high _ (V.B.name (hm j (hW hj))) _ (span_le V.h u))))
  refine screen_at (l:=p) (a:=a) (C:=V.ℓ) hq V.W.positive hc' (Key.span_period slot.high) hn hb
    (σ p) (V.signal p) ?_ ?_
  · intro i hi
    obtain ⟨_,_,_,_,r⟩ := Key.receipt (ht (hW hi))
    exact ⟨(hw i (hW hi)).1,(hw i (hW hi)).2,by rw [← he' i hi]; exact r.aux⟩
  · intro i hi
    obtain ⟨_,_,_,_,r⟩ := Key.receipt (ht (hW hi))
    change _ ∧ (i:ZMod V.s) ∈ frame _ _ _ (ink S V.h u (V.B.col p))
    rw [hl,← he' i hi]
    exact ⟨rfl,r.frame slot⟩

end Erdos749.Basin
