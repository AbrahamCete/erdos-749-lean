import Erdos749.ReefWinch

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

lemma Complete.stack {X Y : Finset ℕ} (h : Complete R X) (g : Complete M Y)
    (hr : 0 < R) (hm : 0 < M) : Complete (R*M) (Reef.stack R X Y) := by
  intro t
  obtain ⟨x,hx,y,hy,he⟩ := h t
  have hh : t + R*M*(x+y) ≡ t [MOD R*M] := by simp [Nat.ModEq]
  have hu : x+y ≤ t + R*M*(x+y) :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hm)).trans (Nat.le_add_left ..)
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' hu).mp
    (he.trans (hh.symm.of_dvd (dvd_mul_right ..)))
  obtain ⟨u,hu',v,hv,he'⟩ := g z
  refine ⟨_,stack_mem.mpr ⟨x,hx,u,hu',rfl⟩,_,stack_mem.mpr ⟨y,hy,v,hv,rfl⟩,?_⟩
  rw [show (x+R*u)+(y+R*v)=(x+y)+R*(u+v) by ring]
  apply ((he'.mul_left' R).add_left (x+y)).trans
  rwa [←hz,Nat.add_sub_of_le hu]

variable {ρ : Fin n → ℕ} {U : Bool → Fin n → Finset ℕ}
    {P : Finset (Fin n) → Finset ℕ} {L : Layout n}

def OrdinaryList (a : ℕ) (ρ : Fin n → ℕ) (L : Layout n) :=
  ∀ I ∈ L, Ordinary a (circumference ρ I)

lemma OrdinaryList.head {I : Finset (Fin n)} (h : OrdinaryList a ρ (I :: L)) :
    Ordinary a (circumference ρ I) := h _ List.mem_cons_self

lemma OrdinaryList.tail {I : Finset (Fin n)} (h : OrdinaryList a ρ (I :: L)) :
    OrdinaryList a ρ L := fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem Atlas.steady (h : Atlas a ρ K B U P) (ho : OrdinaryList a ρ L) :
    Sits (girth ρ L) (insertPanels ρ P {0} L) ∧
      Complete (girth ρ L) (insertPanels ρ P {0} L) ∧
      Sound (girth ρ L) (insertPanels ρ P {0} L) (16384^L.length) := by
  induction L with
  | nil =>
    rw [insertPanels,girth_nil,List.length_nil,pow_zero]
    exact ⟨by simp [Sits],fun t => ⟨0,by simp,0,by simp,by simp [Nat.ModEq,Nat.mod_one]⟩,sound_zero⟩
  | cons I L ih =>
    obtain ⟨hs,hc,hd⟩ := h.panels _ ho.head
    obtain ⟨hs',hc',hd'⟩ := ih ho.tail
    rw [insertPanels,girth_cons,List.length_cons,pow_succ']
    exact ⟨stack_sits hs hs',hc.stack hc' hd.positive hd'.positive,hd.stack hd'⟩

lemma Atlas.rotate (h : Atlas a ρ K B U P) (L : Layout n) (he : ∀ i, census L i ≤ K) :
    Trip (girth ρ L) (yard ρ U (census L)) (middle ρ U L)
      (landing ρ U P a L) (B^L.length) := by
  induction L with
  | nil =>
    rw [girth_nil,census,middle,landing,yard_zero,List.length_nil,pow_zero]
    exact trip_zero
  | cons I L ih =>
    rw [girth_cons,census,flat_peel _ _ _ _ (census_even L),middle,landing,
      List.length_cons,pow_succ']
    exact (h.walk I _ he).stack (ih (pair_later (I := I) he))

theorem Atlas.swing (h : Atlas a ρ K B U P) (L : Layout n) (he : ∀ i, census L i ≤ K) :
    Sits (girth ρ L) (center ρ U (census L)) ∧
    Trip (girth ρ L) (center ρ U (census L)) (middle ρ U L)
      (landing ρ U P a L) (B^L.length) :=
  ⟨clip_sits (h.rotate L he).start.positive _,(h.rotate L he).clip⟩

lemma approach (U : Bool → Fin n → Finset ℕ) (P : Finset (Fin n) → Finset ℕ)
    (ho : OrdinaryList a ρ L) (F : Layout n) :
    landing ρ U P a (L++F) = insertPanels ρ P (landing ρ U P a F) L := by
  induction L with
  | nil => rfl
  | cons I L ih =>
    rw [List.cons_append,landing,ite_eq_left ho.head,insertPanels,ih ho.tail]

lemma arrive (U : Bool → Fin n → Finset ℕ) (P : Finset (Fin n) → Finset ℕ)
    (ho : OrdinaryList a ρ L) : landing ρ U P a L = insertPanels ρ P {0} L := by
  simpa only [List.append_nil,landing] using approach U P ho []

end Erdos749.Reef
