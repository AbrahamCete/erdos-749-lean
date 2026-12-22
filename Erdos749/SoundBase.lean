import Erdos749.SoundCharts

/-! A settled row with a fixed descriptor for each integer in it.
Nothing about the next high selector enters a descriptor. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}


structure Base (e : ℕ) where
  R : Type
  [ringR : CommRing R]
  [finR : Fintype R]
  f : Word
  n : ℕ
  E : Word →+* R
  st : Station E f
  c : Dial R n
  a : Fin (Power.width e) → R

attribute [instance] Base.ringR Base.finR

def budget (e : ℕ) := 488*e+1

namespace Base
variable (B : Base e)

def height := B.f.natDegree
def depth := B.height/2
def stock := barn (Power.reserve B.height) e B.depth
def A := B.c.atoms (listing B.E B.stock B.a)

lemma packet : Packet B.stock B.depth (budget e) := barn_packet ..
lemma inside (hp : p ∈ B.A) : p < B.n := (B.c.mem_atoms.mp hp).1

lemma pos : 0 < B.n := by
  obtain ⟨i,hi,_⟩ := B.c.hit (B.c.unit 0)
  omega

def θ (i : Fin (Power.width e)) := (B.st.onto (B.a i)).choose

lemma encode (i : Fin (Power.width e)) : B.E (B.θ i) = B.a i :=
  (B.st.onto (B.a i)).choose_spec

lemma encoded (i : Tags e) : B.E (tag B.θ i) = tag B.a i := by
  simp [tag,B.encode]

def Names (p : ℕ) (u : Tags e × Word) :=
  u.1 ∈ names e ∧ u.2 ∈ B.stock ∧ IsUnit (tag B.a u.1) ∧
  B.E u.2 = B.c.read p * tag B.a u.1

lemma names_exist (hp : p ∈ B.A) : ∃ u, B.Names p u := by
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (B.c.mem_atoms.mp hp).2
  obtain ⟨_,P,hP,_,_,hu,he⟩ := mem_offer.mp hx
  exact ⟨(i,P),hi,hP,hu,he.symm⟩

def entry (p : ℕ) : Tags e × Word :=
  if hp : p ∈ B.A then (B.names_exist hp).choose else (∅,0)

def col (p : ℕ) := (B.entry p).1
def pat (p : ℕ) := (B.entry p).2

lemma descr (hp : p ∈ B.A) : B.Names p (B.entry p) := by
  rw [entry,dite_eq_left hp]
  exact (B.names_exist hp).choose_spec

lemma name (hp : p ∈ B.A) : B.col p ∈ names e := (B.descr hp).1
lemma kept (hp : p ∈ B.A) : B.pat p ∈ B.stock := (B.descr hp).2.1
lemma unit (hp : p ∈ B.A) : IsUnit (tag B.a (B.col p)) := (B.descr hp).2.2.1
lemma read (hp : p ∈ B.A) : B.E (B.pat p) = B.c.read p * B.E (tag B.θ (B.col p)) := by
  rw [B.encoded]; exact (B.descr hp).2.2.2

lemma unique (hp : p ∈ B.A) (hq : q ∈ B.A) (hc : B.col p = B.col q)
    (ht : B.pat p = B.pat q) : p=q := by
  apply B.c.within (B.inside hp) (B.inside hq)
  have he := congrArg B.E ht
  rw [B.read hp,B.read hq,hc,B.encoded] at he
  exact (B.unit hq).mul_right_cancel he

def serial (i : Tags e) (Q : Word) : ℕ :=
  if h : ∃ p ∈ B.A, B.col p = i ∧ B.pat p = Q then h.choose else 0

lemma serial_pat (hp : p ∈ B.A) : B.serial (B.col p) (B.pat p) = p := by
  have hh : ∃ q ∈ B.A, B.col q = B.col p ∧ B.pat q = B.pat p := ⟨p,hp,rfl,rfl⟩
  rw [serial,dite_eq_left hh]
  exact B.unique hh.choose_spec.1 hp hh.choose_spec.2.1 hh.choose_spec.2.2

def target (t : ℕ) := (B.st.onto (B.c.read t)).choose

lemma locate (t : ℕ) : B.E (B.target t) = B.c.read t := (B.st.onto (B.c.read t)).choose_spec

end Base

end Erdos749.Sound
