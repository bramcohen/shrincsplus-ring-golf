import Uniform2754ChainLateProofSatRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000


def PoolBound (n b : ℕ) (F : Fin 44 → Sheet) (Q : Page) :=
  ∀ i k r, k+r ≤ n → (∑ p ∈ dates b, (F p).other i k r) ≤ Q.pool i k

structure Majorant (n b : ℕ) (F : Fin 44 → Sheet) (Q : Page) : Prop where
  fine : FineBound n b (dates b) F Q
  pool : PoolBound n b F Q

variable {u n b : ℕ} {D : ℕ → Deck} {S : ℕ → Fin 4 → Sheet}
    {I : ℕ → Page} {Q : Page} {A : Deck}

theorem terminalFine (ok : Invoices n S I) (hb : b ≤ 10)
    (u : ℕ) (D : ℕ → Deck) (i : Bool) {age : ℕ} {w v : Window} (hv : WindowCovers n age w v) :
    (if 8 ≤ b then ∑ c : Fin 4, (book u n D S b (stamp b c)).kept i w else 0) ≤
      price b (I b) i age v := by
  simp only [endBook u n D S hb]
  split
  · rename_i lo
    unfold price
    split
    · have sz := hv.size
      refine le_trans ?_ ((ok b lo hb).2 i v.k (by omega))
      apply sum_le_sum
      intro c _
      rw [←hv.center]
      exact menuOther _ _ _ _ _ (by have := hv.concrete; omega) le_rfl
    exact menuBound ok lo hb hv i
  exact Nat.zero_le _

theorem terminalPool (ok : Invoices n S I) (hb : b ≤ 10)
    (u : ℕ) (D : ℕ → Deck) (i : Bool) (k r : ℕ) (hr : k+r ≤ n) :
    (if 8 ≤ b then ∑ c : Fin 4, (book u n D S b (stamp b c)).other i k r else 0) ≤
      (I b).pool i k := by
  simp only [endBook u n D S hb]
  split
  · exact (ok b (by assumption) hb).2 i k (by omega)
  exact Nat.zero_le _

theorem costPool (hu : Width u) (hb : b ≤ 10) (hn : n ≤ 28)
    (ok : Agrees A 28 u b) (d : Agrees (D b) n u b)
    (h : Majorant n (b+1) (book u n D S (b+1)) Q)
    (i : Bool) (k r : ℕ) (hr : k+r ≤ n) :
    (∑ p ∈ dates (b+1), (book u n D S b p).other i k r) ≤
      (if b = 10 then 0 else Packed.upward (high u b n A Q i k 0) (Packed.scale u b n 1)) + 12 := by
  split
  · subst b; rw [past,sum_empty]; exact Nat.zero_le _
  refine le_trans (le_of_eq (sum_congr rfl (poolStep (S:=S) hu d i k r))) ?_
  exact sumUp (scalePos hu b n) _ (poolBound hu (by omega) hn ok hr i 0 _ Q h.pool)

theorem costFine (hu : Width u) (hb : b ≤ 10) (hn : n ≤ 28)
    (ok : Agrees A 28 u b) (d : Agrees (D b) n u b)
    (h : Majorant n (b+1) (book u n D S (b+1)) Q)
    (i : Bool) {age : ℕ} {w v : Window} (hw : Badges.boost w = w) (hv : WindowCovers n age w v) :
    (∑ p ∈ dates (b+1), (book u n D S b p).kept i w) ≤
      (if b = 10 then 0 else Packed.upward
        (low u b n A Q i age v + high u b n A Q i v.k (cut b n v.k)) (Packed.scale u b n 1)) + 12 := by
  split
  · subst b; rw [past,sum_empty]; exact Nat.zero_le _
  refine le_trans (le_of_eq (sum_congr rfl (keptStep (S:=S) hu d i w))) ?_
  apply sumUp (scalePos hu b n)
  rw [sum_add_distrib]
  apply Nat.add_le_add (lowBound hu (by omega) hn ok h.fine hw hv i)
  rw [←hv.center]
  exact poolBound hu (by omega) hn ok (by have := hv.concrete; omega) i _ _ Q h.pool

theorem oneStep (hu : Width u) (hb : b ≤ 10) (hn : n ≤ 28)
    (ok : Agrees A 28 u b) (d : Agrees (D b) n u b) (inv : Invoices n S I)
    (h : Majorant n (b+1) (book u n D S (b+1)) Q) :
    Majorant n b (book u n D S b) (advance u b n A (I b) Q) := by
  constructor
  · intro i age w v hw hv
    rw [datesSum hb]
    refine le_trans (Nat.add_le_add (terminalFine inv hb u D i hv)
      (costFine hu hb hn ok d h i hw hv)) ?_
    unfold price
    split
    · rename_i z
      have e : cut b n v.k = 0 := by unfold cut; rw [if_neg z.1]; omega
      have g : low u b n A Q i age v = 0 := by simp [low,e,compact]
      rw [g,e,zero_add,←Nat.add_assoc]
      exact rounded ..
    rw [←Nat.add_assoc]
    exact rounded ..
  intro i k r hr
  rw [datesSum hb]
  refine le_trans (Nat.add_le_add (terminalPool inv hb u D i k r hr)
    (costPool hu hb hn ok d h i k r hr)) ?_
  rw [←Nat.add_assoc]
  exact rounded ..

#print axioms oneStep

theorem allSteps (hu : Width u) (hn : n ≤ 28) (A D : ℕ → Deck)
    (ok : ∀ b, b ≤ 10 → Agrees (A b) 28 u b)
    (d : ∀ b, b ≤ 10 → Agrees (D b) n u b) (inv : Invoices n S I)
    (j : ℕ) (hj : j ≤ 10) :
    Majorant n (10-j) (book u n D S (10-j)) (run u n A I j) := by
  induction j with
  | zero =>
    rw [Nat.sub_zero,run]
    apply oneStep hu le_rfl hn (ok _ le_rfl) (d _ le_rfl) inv
    constructor
    · intro i age w v _ _
      rw [past,sum_empty]
      exact Nat.zero_le _
    intro i k r _
    rw [past,sum_empty]
    exact Nat.zero_le _
  | succ j ih =>
    rw [run]
    apply oneStep hu (by omega) hn (ok _ (by omega)) (d _ (by omega)) inv
    rw [show 10-(j+1)+1=10-j by omega]
    exact ih (by omega)

theorem roots (hu : Width u) (hn : n ≤ 28) (A D : ℕ → Deck)
    (ok : ∀ b, b ≤ 10 → Agrees (A b) 28 u b)
    (d : ∀ b, b ≤ 10 → Agrees (D b) n u b) (inv : Invoices n S I) :
    (∑ p ∈ dates 0, entry u n (block p) 0 D (cuts n)
      (menu n (S (block p).val (digit p)))) ≤ result u n A I := by
  have h := (allSteps hu hn A D ok d inv 10 le_rfl).fine
  unfold entry Packed.beginning result
  rw [sum_comm]
  apply sum_le_sum
  intro k hk
  rw [←mul_sum,←mul_sum,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have good : WindowCovers n 3 (origin k) (origin k) :=
    ⟨by simp only [origin]; have := mem_range.mp hk; omega,
     rfl,rfl,rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  have e := h false 3 _ _ rfl good
  exact e

#print axioms roots
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
