import Erdos749.ReedCounter

/-! A coordinate station is a concrete model of a finite binary
polynomial quotient. Products of coprime stations append CRT places. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {R S : Type*} [CommRing R] [CommRing S]

structure Station (E : Word →+* R) (f : Word) : Prop where
  monic : f.Monic
  onto : Function.Surjective E
  kernel : ∀ p : Word, E p = 0 ↔ f ∣ p

namespace Station
variable {E : Word →+* R} {E' : Word →+* S} {f g p q : Word} (D : Station E f)
include D

lemma low (h : E p = E q) : p %ₘ f = q %ₘ f :=
  modByMonic_eq_of_dvd_sub D.monic ((D.kernel _).mp (by rwa [map_sub,sub_eq_zero]))

lemma high (p : Word) : E (p %ₘ f) = E p := by
  rw [← sub_eq_zero,← map_sub,D.kernel]
  exact dvd_modByMonic_sub _ _

lemma tiny (hp : p ∈ box f.natDegree) : p %ₘ f = p := by
  rw [modByMonic_eq_self_iff D.monic,degree_eq_natDegree D.monic.ne_zero]
  exact mem_box.mp hp

lemma small : Set.InjOn E ↑(box f.natDegree) := by
  intro p hp q hq he
  exact (D.tiny hp).symm.trans ((D.low he).trans (D.tiny hq))

lemma volume [Fintype R] : Fintype.card R = 2^f.natDegree := by
  rw [← card_box, ← card_image_of_injOn D.small]
  symm
  apply (card_eq_iff_eq_univ _).mpr
  exact eq_univ_of_forall fun x => by
    obtain ⟨p,rfl⟩ := D.onto x
    exact mem_image.mpr ⟨p %ₘ f,mem_box.mpr
      (by rw [← degree_eq_natDegree D.monic.ne_zero]; exact degree_modByMonic_lt p D.monic),
      D.high _⟩

lemma append (D' : Station E' g) (hc : IsCoprime f g) :
    Station (E.prod E') (f*g) := by
  have hf : E f = 0 := (D.kernel _).mpr dvd_rfl
  have hg : E' g = 0 := (D'.kernel _).mpr dvd_rfl
  refine ⟨D.monic.mul D'.monic,?_,?_⟩
  · rintro ⟨x,y⟩
    obtain ⟨p,rfl⟩ := D.onto x
    obtain ⟨q,rfl⟩ := D'.onto y
    obtain ⟨a,b,he⟩ := hc
    have hu := congrArg E he
    have hv := congrArg E' he
    simp [hf] at hu
    simp [hg] at hv
    refine ⟨p * (b*g) + q * (a*f),?_⟩
    simp [hf,hg,hu,hv]
  · intro p
    rw [RingHom.prod_apply,Prod.mk_eq_zero,D.kernel,D'.kernel]
    exact ⟨fun h => hc.mul_dvd h.1 h.2,fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩⟩

lemma locate {s t : ℕ} (a : Fin s → R) (b : Fin t → R) (x : R) :
    ∃ (a' : Fin s → Word) (b' : Fin t → Word) (x' : Word),
      ∀ (i : Label s) (j : Label t) (p : Word),
      E p = x * tag a i * tag b j → p %ₘ f = residue f x' a' b' i j := by
  choose a' ha using fun i => D.onto (a i)
  choose b' hb using fun i => D.onto (b i)
  obtain ⟨x',rfl⟩ := D.onto x
  refine ⟨a',b',x',fun i j p hp => ?_⟩
  unfold residue
  apply D.low
  simp [map_sum,ha,hb,hp,tag]

lemma locate_self {s : ℕ} (a : Fin s → R) (x : R) :
    ∃ (a' : Fin s → Word) (x' : Word),
      ∀ (i j : Label s) (p : Word),
      E p = x * tag a i * tag a j → p %ₘ f = residue f x' a' a' i j := by
  choose a' ha using fun i => D.onto (a i)
  obtain ⟨x',rfl⟩ := D.onto x
  refine ⟨a',x',fun i j p hp => ?_⟩
  apply D.low
  simp [map_sum,ha,hp,tag]

end Station

end Erdos749.Reed
