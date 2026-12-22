import Erdos749.SoundWheel
import Erdos749.SoundShelter

/-! We can afford all positive steps and all factors up to the final
settled period; this needs no look-ahead into any random shift. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}


lemma moved {K : Type} [Field K] [DecidableEq K] {X : Finset K} {a : K × K}
    (ha : a.1 ≠ 0) (hh : Page.Covers X X) (hc : Trellis.Bound X X c) :
    Page.Covers (X.image (move a)) (X.image (move a)) ∧
      Trellis.Bound (X.image (move a)) (X.image (move a)) c := by
  let f (z : K) := (z-a.2-a.2)/a.1
  have he (x y z : K) : move a x + move a y = z ↔ x+y=f z := by
    unfold f move
    rw [eq_div_iff ha]
    constructor <;> intro hh
    · linear_combination hh
    · linear_combination hh
  constructor
  · intro z
    obtain ⟨x,hx,y,hy,hu⟩ := hh (f z)
    exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,(he ..).mpr hu⟩
  intro z
  apply le_trans _ (hc (f z))
  refine card_le_card_of_surjOn (move a) ?_
  intro x hx
  obtain ⟨hx,hy⟩ := Trellis.mem_meet.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,hv'⟩ := mem_image.mp hy
  have h := (he ..).mp (show move a u + move a v = z by rw [hv',add_sub_cancel])
  exact ⟨u,Trellis.mem_meet.mpr ⟨hu,by rw [← h,add_sub_cancel_left]; exact hv⟩,rfl⟩

def tierMax (e : ℕ) := 2^(2*scale e)

structure Ballast (e R c : ℕ) (A : Finset (ZMod R)) : Prop where
  lower : 2^(100*scale e) < R
  upper : R ≤ 2^(100*scale e+1)
  cover : Page.Covers A A
  cap : Trellis.Bound A A c
  test : ∀ b k, 0 < b → b ≤ tierMax e → 0 < k → k ≤ tierMax e → Flat A b k

lemma beyond (hl : 2^(100*scale e) < R) : tierMax e < R :=
  (Nat.pow_le_pow_right (by decide)
    (show 2*scale e ≤ 100*scale e by omega)).trans_lt hl

lemma Ballast.guard [Fact R.Prime] (hA : Ballast e R c A) (G : Arc e) : Guard G R :=
  ⟨(Fact.out : R.Prime).pos,(Fact.out : R.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (G.B _).pos ((G.upper le_rfl).trans_lt (beyond hA.lower)))⟩

lemma grid_small [Fact R.Prime] (hl : 2^(100*scale e) < R) (hA : Page.Covers A A) :
    2 * (tierMax e * tierMax e) * tierMax e ^ 3 < #A := by
  have hs := Nat.two_pow_pos (1002*e)
  have he : 2 * (tierMax e * tierMax e) * tierMax e ^ 3 ≤ 2^(50*scale e) := by
    unfold tierMax
    rw [← pow_mul,← pow_add,← pow_succ',← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold scale; omega
  apply he.trans_lt
  by_contra! h
  have hx := (covers_size hA).trans (Nat.mul_le_mul h h)
  rw [← pow_add,show 50*scale e+50*scale e=100*scale e by omega] at hx
  exact hl.not_ge hx

theorem ballast : ∃ c > 0, ∀ e : ℕ, 2048 ≤ e →
    ∃ (R : ℕ) (_ : Fact R.Prime) (A : Finset (ZMod R)), Ballast e R c A := by
  obtain ⟨c,hc,hw⟩ := wheels
  refine ⟨c,hc,?_⟩
  intro e he
  let D := scale e
  obtain ⟨R,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(100*D))
    (Nat.two_pow_pos _).ne'
  let : Fact R.Prime := ⟨hp⟩
  rw [← pow_succ'] at hu
  obtain ⟨X,hX,hc⟩ := hw D ((le_trans (by decide) he).trans (scale_lower e)) R hl hu
  let m := tierMax e
  let T := Icc 1 m ×ˢ Icc 1 m
  have ht : #T = m*m := by simp [T]
  have hs : m < R := beyond hl
  obtain ⟨a,ha,hf⟩ := flat_book (T:=T) (m:=m) (B:=X) (by
    rintro ⟨b,k⟩ hb
    obtain ⟨hb,hk⟩ := mem_product.mp hb
    exact ⟨fun hz => Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hb).1
      ((mem_Icc.mp hb).2.trans_lt hs) ((ZMod.natCast_eq_zero_iff ..).mp hz),mem_Icc.mp hk⟩)
    (Nat.two_pow_pos _) hs.le (by rw [ht]; exact grid_small hl hX)
  obtain ⟨hs,hb⟩ := moved ha hX hc
  exact ⟨R,inferInstance,_,hl,hu,hs,hb,fun b k h h' g g' =>
    hf (b,k) (mem_product.mpr ⟨mem_Icc.mpr ⟨h,h'⟩,mem_Icc.mpr ⟨g,g'⟩⟩)⟩

end Erdos749.Sound
