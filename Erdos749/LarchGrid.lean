import Erdos749.LarchSpacing

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Larch
open Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! A dyadic mesh with independent control of the number of cuts in
each octave. Meshes may get arbitrarily fine after any fixed epoch. -/

variable {f : ℕ → ℕ}

def mesh (f : ℕ → ℕ) (n : ℕ) := 2^(band n - f (band n))

def centers (f : ℕ → ℕ) : Set ℕ := {n | 0 < n ∧ mesh f n ∣ n}

def room (f : ℕ → ℕ) (n : ℕ) := mesh f n - mesh f n / 2

def fee (f : ℕ → ℕ) (n : ℕ) := 10001*2^f (band n)

lemma mesh_pos (f : ℕ → ℕ) (n : ℕ) : 0 < mesh f n := by unfold mesh; positivity

lemma room_pos (f : ℕ → ℕ) (n : ℕ) : 0 < room f n := by
  have := mesh_pos f n
  unfold room
  omega

lemma mesh_le (f : ℕ → ℕ) (n : ℕ) : mesh f n ≤ 2^band n :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

lemma mesh_end (hb : b ∈ centers f) : b + mesh f b ≤ 2^(band b+1) := by
  have hd : mesh f b ∣ 2^(band b+1) := Nat.pow_dvd_pow _ (by omega)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (band_upper b)) (Nat.dvd_sub hd hb.2)
  have := band_upper b
  omega

lemma mesh_step (hf : Monotone f) (ha : a ∈ centers f) (hb : b ∈ centers f)
    (hl : b < a) : b + room f b + mesh f a / 5000 ≤ a := by
  have hab := band_mono hl.le
  have ha' := band_lower ha.1.ne'
  have he := mesh_end hb
  have hv := mesh_le f a
  unfold room
  by_cases hh : band b+1 < band a
  · have hh' := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show band b+1+1 ≤ band a by omega)
    rw [pow_succ] at hh'
    omega
  have h₁ : b + mesh f b ≤ a := by
    rcases hab.eq_or_lt with he'|hl'
    · have hq : mesh f b = mesh f a := by simp [mesh,he']
      have hd : mesh f b ∣ a := hq.symm ▸ ha.2
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub hd hb.2)
      omega
    exact he.trans ((Nat.pow_le_pow_right (by decide) hl').trans ha')
  have hf' := hf hab
  have h₂ : mesh f a ≤ mesh f b * 2 := by
    unfold mesh
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma mesh_cost (f : ℕ → ℕ) (n : ℕ) : toll n (mesh f n / 5000) ≤ fee f n := by
  have h₁ : n+1 ≤ 2^f (band n) * mesh f n * 2 := by
    apply (show n+1 ≤ 2^(band n+1) from band_upper n).trans
    unfold mesh
    rw [pow_succ,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ := Nat.mul_le_mul_left (2^f (band n))
    (show mesh f n * 2 ≤ 10000*(mesh f n/5000+1) by omega)
  rw [← mul_assoc, ← mul_assoc, mul_comm _ 10000] at h₂
  have h₃ : n+1 ≤ (mesh f n/5000+1)*(10000*2^f (band n)) := by
    rw [mul_comm (mesh f n/5000+1)]
    exact h₁.trans h₂
  have := Nat.div_le_of_le_mul h₃
  have : 0 < 2^f (band n) := by positivity
  unfold toll fee
  omega

lemma meshes (hf : Monotone f) :
    Spaced (centers f) (room f) (fun n => mesh f n / 5000) (fee f) := by
  refine ⟨fun _ h => h.1,fun a => ?_,fun _ ha _ hb hl => mesh_step hf ha hb hl,
    fun _ _ => mesh_cost ..⟩
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · have : mesh f 0 ≤ 1 := by simpa [band] using mesh_le f 0
    omega
  exact Nat.div_le_div_right ((mesh_le f a).trans (band_lower ha.ne'))

def marks (f : ℕ → ℕ) := nest (centers f) (room f)

lemma marks_main (ha : a ∈ centers f) (d : ℕ) : a ∈ marks f (d+1) := by
  simpa only [marks,add_zero] using nest_step ha (zero_nest (w:=room f) d) (room_pos f a)

lemma marks_add (ha : a ∈ centers f) (hb : b ∈ marks f d) (hs : b < room f a) :
    a+b ∈ marks f (d+1) := nest_step ha hb hs

theorem grid (h : Budget C J) (hf : Monotone f) (d : ℕ) :
    ∃ A : Set ℕ, (∀ t, sumRep A t ≤ 512*(J^(d+1+1)*fee f (Nat.log 4 t))) ∧
      ∀ n ∈ marks f d, Full A n := by
  apply spaced h (meshes hf) _ _ d
  · exact fun _ _ hl => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (hf (band_mono hl)))
  unfold fee
  have : 0 < 2^f (band 0) := by positivity
  omega

end Erdos749.Larch
