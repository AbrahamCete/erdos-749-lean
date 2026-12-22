import Erdos749.FirPrimes

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Fir
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

variable {S T : Finset ℕ}

lemma size (h : Large t T) : 2^(t*T.card) ≤ base T := by
  rw [pow_mul,← prod_const]
  exact prod_le_prod fun _ hp => (h _ hp).2.1.le

theorem numbers (ht : 32 ≤ t) (hj : j ≤ t) :
    ∃ T S : Finset ℕ, T.card = 2*2^j ∧ Large t T ∧
      Cards S (height t) 1 (2*t*2^j) ∧
      2^((t-j+10)*2^j) ≤ (tails (base T) S).card := by
  obtain ⟨T,ht',hp⟩ := primes ht (n:=2*2^j)
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) hj))
  obtain ⟨P,hu,hq⟩ := primes ht le_rfl
  have hc {n} := seed_cheap (n:=n) (u:=2^j) (S:=P) (L:=height t) (fun p hh =>
    ⟨(hq _ hh).1,(hq _ hh).2.2⟩)
  refine ⟨T,seed P (2^j),ht',hp,?_,?_⟩
  · intro n hn
    obtain ⟨hs,he⟩ := hc hn
    rw [pow_mul]
    exact ⟨single hs,he.trans (Nat.pow_le_pow_left (short ht).le _)⟩
  have hh : (height t)^(2^j) < base T := by
    refine lt_of_lt_of_le ?_ (size hp)
    rw [ht',show t*(2*2^j)=2*t*2^j by ring,pow_mul]
    exact Nat.pow_lt_pow_left (short ht) (by positivity)
  rw [tallies (fun x hx => (hc hx).2.trans_lt hh),
    seed_card (fun p hh => (hq _ hh).1),hu,pow_mul]
  refine choose_room ?_ (by positivity)
  rw [mul_assoc,← pow_add,show j+(t-j+10)=10+t by omega,pow_add]
  exact le_of_eq (by ring)

lemma spread (ht : 32 ≤ t) (hT : T.card = 2*2^j) (hp : Large t T)
    (he : 2^((t-j+10)*2^j) ≤ (tails (base T) S).card) :
    ∃ I ⊆ T, (t-j+1)*2^j ≤ 6*(t*I.card) ∧
       ∀ a : ℕ, ∃ n ∈ columns S (2*t), n ≡ a [MOD base I] := by
  have hn := image_nonempty.mp (card_pos.mp ((by positivity : 0 < 2^((t-j+10)*2^j)).trans_le he))
  obtain ⟨I,hi,W,hw,hv,hu⟩ := alphabet (d:=2) (L:=2^(2*t)) (by decide) hn
    (T:=T) fun p hh => ⟨(hp p hh).1,(hp p hh).1.two_le,
      (hp p hh).2.2.trans (short ht).le⟩
  refine ⟨I,hi,?_,fun a => ?_⟩
  · have hh := he.trans hu
    rw [hT,show 2*2=2^2 by decide,← pow_mul,← pow_mul,← pow_mul,← pow_add] at hh
    have hh' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
    linarith only [hh',show 0 ≤ 2^j from Nat.zero_le _]
  · have hk (p) (hh : p ∈ I) : (a:ZMod p) ∈ columns (W p) (2*t) := by
      have : Fact p.Prime := ⟨(hp p (hi hh)).1⟩
      rw [full (hv _ hh).ge ((hp _ (hi hh)).2.2.trans (short ht).le)]
      exact mem_univ _
    obtain ⟨n,hk',hl⟩ := lift hw (2*t) (fun p => (a:ZMod p)) hk
    exact ⟨n,hk',base_eq (fun p hh => (hp _ (hi hh)).1) hl⟩

theorem stamp (ht : 32 ≤ t) (hj : j ≤ t) :
    ∃ M g : ℕ, (t-j+1)*2^j ≤ 6*g ∧
      Radix (height t) g (2*t) (2*t*2^j+2*(2*t)) M := by
  obtain ⟨T,S,hT,hp,hc,he⟩ := numbers ht hj
  obtain ⟨I,hi,hk,hm⟩ := spread ht hT hp he
  refine ⟨base I,t*I.card,hk,Smooth.prod I id (fun p hh =>
    Smooth.single (hp _ (hi hh)).1.two_le (hp _ (hi hh)).2.2),size (fun _ hh => hp _ (hi hh)),?_⟩
  intro a
  obtain ⟨n,hn,hu⟩ := hm a
  obtain ⟨hs,he'⟩ := cost hc (tall (by omega)) _ n hn
  exact ⟨n,he',hs,hu⟩

end Erdos749.Fir
