import Erdos749.FjordTile

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Joining a cyclic low tile to an ordinary high tile. The low digit is
canonical, but the high digit is not reduced. -/

variable {P Q : Finset (Word a)} {S U : Finset ℕ}
    {σ τ : Word a → ℕ}

structure Deck (C : ℕ) (P : Finset (Word a)) : Prop where
  size : P.card ≤ C*2^a
  self : Bound P P C
  cover : Covers P P

def attach (p : Word a) (x : ℕ) : ℕ := p.val+4^a*x

@[simp] lemma low_attach (p : Word a) (x : ℕ) : (attach p x : Word a) = p := by
  simp only [attach,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
    ZMod.natCast_self,zero_mul,add_zero]

lemma attach_add (p q : Word a) (x y : ℕ) :
    attach p x + attach q y = (p.val+q.val)+4^a*(x+y) := by
  simp only [attach,mul_add]; omega

lemma attach_cover (p q : Word a) (x y : ℕ) {t : Word (a+v)}
    (hl : p+q = (t.val : Word a))
    (hh : ((p.val+q.val)/4^a : ℕ) + (x : Word v) + y = ((t.val/4^a : ℕ) : Word v)) :
    (attach p x : Word (a+v)) + attach q y = t := by
  have hl' : (p.val+q.val)%4^a = t.val%4^a := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using hl
  have hh' : (p.val+q.val)/4^a + (x+y) ≡ t.val/4^a [MOD 4^v] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_add,add_assoc] using hh
  have hd := (Nat.ModEq.refl ((p.val+q.val)%4^a)).add (hh'.mul_left' (4^a))
  rw [mul_add,← add_assoc,Nat.mod_add_div,hl',Nat.mod_add_div,← pow_add] at hd
  rw [← Nat.cast_add,attach_add]
  exact ((ZMod.natCast_eq_natCast_iff ..).mpr hd).trans (ZMod.natCast_zmod_val _)

def join (P : Finset (Word a)) (S : Finset ℕ) (σ : Word a → ℕ) : Finset ℕ :=
  (P ×ˢ S).image fun t => attach t.1 (t.2+σ t.1)

@[simp] lemma mem_join :
    x ∈ join P S σ ↔ ∃ p ∈ P, ∃ y ∈ S, attach p (y+σ p)=x := by
  simp only [join,mem_image,Prod.exists,mem_product]
  aesop

lemma lifted_join (P : Finset (Word a)) (S : Finset ℕ) (σ : Word a → ℕ) (v : ℕ) :
    lifted (a+v) (join P S σ) = join P (lifted v S) σ := by
  ext x
  simp only [mem_lifted,mem_join]
  constructor
  · rintro ⟨i,hi,_,⟨p,hp,y,hy,rfl⟩,rfl⟩
    refine ⟨p,hp,_,⟨i,hi,y,hy,rfl⟩,?_⟩
    unfold attach; rw [pow_add]; ring
  · rintro ⟨p,hp,_,⟨i,hi,y,hy,rfl⟩,rfl⟩
    refine ⟨i,hi,_,⟨p,hp,y,hy,rfl⟩,?_⟩
    unfold attach; rw [pow_add]; ring

/-- After fixing a low summand the high target depends only on the two shifts. -/
def residual (t : ℕ) (p : Word a) (σ τ : Word a → ℕ) : ℕ :=
  let q := (t : Word a)-p
  (t-(p.val+q.val))/4^a - (σ p+τ q)

lemma join_ways (P Q : Finset (Word a)) (S U : Finset ℕ) (σ τ : Word a → ℕ) (t : ℕ) :
    ways (join P S σ) (join Q U τ) t ≤
      ∑ p ∈ Trellis.meet P Q t, ways S U (residual t p σ τ) := by
  let f (p : Word a) (z : Pair) : Pair :=
    (attach p (z.1+σ p),attach ((t : Word a)-p) (z.2+τ ((t : Word a)-p)))
  refine (by_cover _ (Trellis.meet P Q t)
    (fun p => (solutions S U (residual t p σ τ)).image (f p)) ?_).trans
      (sum_le_sum (fun _ _ => card_image_le))
  rintro ⟨x,y⟩ hz
  obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hz
  change x ∈ _ at hx
  change y ∈ _ at hy
  change x+y=t at he
  obtain ⟨p,hp,x',hx',rfl⟩ := mem_join.mp hx
  obtain ⟨q,hq,y',hy',rfl⟩ := mem_join.mp hy
  have he' : (t:Word a)-p = q := by
    rw [← he,Nat.cast_add,low_attach,low_attach,add_sub_cancel_left]
  refine ⟨p,mem_meet.mpr ⟨hp,he'.symm ▸ hq⟩,mem_image.mpr ⟨(x',y'),
    mem_solutions.mpr ⟨⟨hx',hy'⟩,?_⟩,by simp only [f,he']⟩⟩
  simp only [residual,he']
  rw [← he,attach_add,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by positivity)]
  omega

lemma join_tile (hP : Deck C P) (hS : Tile D v S) (ha : 1 ≤ a)
    (hσ : ∀ p, σ p < 2^v) :
    Tile (C*D) (a+v) (join P S σ) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,_,x,hx,rfl⟩ := mem_join.mp hz
    have h₁ : 2*2^a ≤ (4:ℕ)^a := by
      rw [show (4:ℕ)=2*2 by rfl,mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
    have h₂ : x+σ p+1+2*2^v ≤ 4*4^v := by
      have := hS.room x hx; have := hσ p; omega
    have h₃ := Nat.mul_le_mul_left (4^a) h₂
    have h₄ := Nat.mul_le_mul_right (2^v) h₁
    have := ZMod.val_lt p
    rw [attach,pow_add,pow_add,mul_add]
    simp only [mul_add,mul_one,mul_left_comm (4^a) 2,mul_left_comm (4^a) 4,
      mul_assoc] at h₃ h₄
    omega
  · refine card_image_le.trans ?_
    rw [card_product,pow_add]
    exact (Nat.mul_le_mul hP.size hS.size).trans (by exact le_of_eq (by ring))
  · intro t
    refine (join_ways ..).trans ?_
    calc
      _ ≤ ∑ _ ∈ Trellis.meet P P (t:Word a), D := sum_le_sum (fun _ _ => hS.self _)
      _ = mixed P P t * D := by simp [mixed]
      _ ≤ _ := Nat.mul_le_mul_right _ (hP.self _)
  · intro t
    obtain ⟨p,hp,q,hq,hl⟩ := hP.cover t.val
    obtain ⟨x,hx,y,hy,hh⟩ := hS.cover
      (((t.val/4^a : ℕ) : Word v) - (((p.val+q.val)/4^a : ℕ) : Word v) - σ p - σ q)
    refine ⟨_,mem_join.mpr ⟨p,hp,x,hx,rfl⟩,_,mem_join.mpr ⟨q,hq,y,hy,rfl⟩,
      attach_cover p q _ _ hl ?_⟩
    rw [Nat.cast_add,Nat.cast_add]
    linear_combination (norm := abel) hh

end Erdos749.Fjord
