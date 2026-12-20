import Erdos749.RelayPins

open Finset Real AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Plan
open Erdos749.Tagged.Scheme (flip_sum)
variable (a : Plan) {p k l N : ℕ} {R : Row p}

lemma slot_exists (k : ℕ) : (slots k).Nonempty :=
  card_pos.mp (by rw [slot_count]; positivity)

lemma available (k : ℕ) : (univ : Finset (a.Draws k)).Nonempty := by
  obtain ⟨w,hw⟩ := slot_exists k
  exact ⟨fun _ => ⟨w,hw⟩,mem_univ _⟩

lemma sample (h : a.Thin R k l) (x : Link) (hx : x ∈ a.shelf k l) :
    (univ.filter (fun σ => a.g+1 ≤ (a.hit R k l σ x).card)).card *
        (2^(b*k))^(a.g+1) ≤ (2^(3*k))^(a.g+1) * Fintype.card (a.Draws k) := by
  have he := subset_rate (a.core.words (a.recent k) k) (slots k)
    (fibre R k l (a.shelf k l) x) (fun y : Link => a.lead y.1) (a.picked k)
    (fun y hy => (a.info (s := a.recent k) (k := k) (mem_product.mp (mem_filter.mp hy).1).1).1)
    (by
      intro y _ h σ τ hs ht
      apply Subtype.ext
      simpa only [act,dite_eq_left h] using hs.symm.trans ht)
    (fun σ => a.distinct R σ x) (a.g+1)
  rw [slot_count] at he
  exact he.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h _ hx) _))

lemma expected (h : a.Thin R k l) :
    (∑ σ, (a.suspects R k l σ).card) * (2^(b*k))^(a.g+1) ≤
      (a.shelf k l).card * ((2^(3*k))^(a.g+1) * Fintype.card (a.Draws k)) := by
  let G := fun x => univ.filter (fun σ => a.g+1 ≤ (a.hit R k l σ x).card)
  have he := flip_sum univ (a.shelf k l) (a.suspects R k l) G
    (fun _ _ => filter_subset _ _) (fun _ _ => filter_subset _ _)
    (fun _ _ x hx => by simp [suspects,G,hx]) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at he
  rw [he,Finset.sum_mul]
  apply le_trans (sum_le_sum (s := a.shelf k l) (a.sample h))
  rw [sum_const,smul_eq_mul]

def Pass (R : Row p) (k l : ℕ) (σ : a.Draws k) :=
  (a.suspects R k l σ).card * 2^(3*k) ≤ 2^(a.size (a.recent k) k)

lemma charge (hk : a.start ≤ k) (hl : a.start ≤ l) (ht : l < k) (h : a.Thin R k l) :
    Risk univ (2^(2*k)) (a.Pass R k l) := by
  let s := a.recent k
  let M := Fintype.card (a.Draws k)
  apply Risk.markov (T := 2^(a.size s k)) (f := fun σ => (a.suspects R k l σ).card*2^(3*k))
    (by positivity) _ (fun _ _ h => h)
  apply le_of_mul_le_mul_right _ (show 0 < (2^(b*k))^(a.g+1) by positivity)
  rw [← Finset.sum_mul,card_univ]
  calc
    _ = ((∑ σ, (a.suspects R k l σ).card) * (2^(b*k))^(a.g+1))*2^(5*k) := by
      rw [show 5*k = 3*k+2*k by omega,pow_add]; ring
    _ ≤ (a.shelf k l).card * ((2^(3*k))^(a.g+1)*M)*2^(5*k) :=
      Nat.mul_le_mul_right _ (a.expected h)
    _ ≤ 2^(a.gross s k l)*((2^(3*k))^(a.g+1)*M)*2^(5*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (a.pool_count hk hl s))
    _ = 2^(a.gross s k l+3*k*(a.g+1)+5*k)*M := by rw [pow_add,pow_add,← pow_mul]; ring
    _ ≤ 2^(a.size s k+b*k*(a.g+1))*M := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      unfold gross s
      linarith only [a.near_cost hk ht]
    _ = _ := by rw [pow_add,pow_mul]; unfold M; ring

def Fits (R : Row p) (L k : ℕ) (τ : Word → Word) :=
  (∀ w, τ w ∈ slots k) ∧ ∃ σ : a.Draws k, τ = a.act k σ ∧
    ∀ l ∈ Ico L k, l < a.time k → a.Near k l → a.Pass R k l σ

lemma select (L : ℕ) (hL : a.start ≤ L) (hk : L ≤ k)
    (h : ∀ l ∈ Ico L k, a.Ready R k l) :
    ∃ τ : Word → Word, a.Fits R L k τ := by
  let F := fun l σ => l < a.time k → a.Near k l → a.Pass R k l σ
  have hr : Risk univ (2^k) (fun σ => ∀ l ∈ Ico L k, F l σ) := by
    apply Risk.all (F := F) (2^k) (by positivity)
    · rw [Nat.card_Ico]
      exact (Nat.sub_le _ _).trans (Nat.lt_two_pow_self (n := k)).le
    intro l hl
    by_cases h₁ : l < a.time k ∧ a.Near k l
    · obtain ⟨hl',ht⟩ := mem_Ico.mp hl
      rw [← pow_add,← two_mul]
      exact (a.charge (hL.trans hk) (hL.trans hl') ht ((h l hl h₁.1).1 h₁.2)).mono
        fun _ _ he _ _ => he
    · exact Risk.sure fun _ _ h₂ h₃ => (h₁ ⟨h₂,h₃⟩).elim
  have hc : ∃ σ, ∀ l ∈ Ico L k, F l σ := by
    by_contra! hn
    have he : failure univ (fun σ => ∀ l ∈ Ico L k, F l σ) = univ := by
      ext σ
      rw [mem_failure]
      obtain ⟨l,hl,hh⟩ := hn σ
      exact ⟨And.left,fun h => ⟨h,fun he => hh (he l hl)⟩⟩
    unfold Risk at hr
    rw [he] at hr
    have hpos := card_pos.mpr (a.available k)
    have ht := Nat.lt_two_pow_self (n := k)
    have := (a.init (hL.trans hk)).1
    exact (lt_of_eq_of_lt (Nat.mul_one _).symm
      (Nat.mul_lt_mul_of_pos_left (by omega : 1 < 2^k) hpos)).not_ge hr
  obtain ⟨σ,hσ⟩ := hc
  exact ⟨a.act k σ,a.acts σ,σ,rfl,hσ⟩

end Plan

end Erdos749.Relay
