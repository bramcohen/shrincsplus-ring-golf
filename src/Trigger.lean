import Windows
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit

def ordinaryPrice (r s : ℕ) : ℚ :=
  if s-r≤2 then 0 else if s-r≤4 then 1/2 else dormant s

def boost (v x : Path) (n : ℕ) : ℚ :=
  if n<38 ∧ pulse (edge v n) (edge x n)=Pulse.send then 2 else 1

theorem minimum (s : ℕ) (h : 2 ≤ s) : 1/4 ≤ dormant s := by
  unfold dormant
  split_ifs <;> first | omega | norm_num

theorem leftShift (a t : Token) (c : touch a t) (neq : child a ≠ child t) :
    shift a t=side t%2049 ∨ (pulse a t=Pulse.send ∧ shift a t=(2*side t)%2049) := by
  by_cases e : a.1=t.1
  · rcases shared a t e with u|u
    · exact (neq u.2.1).elim
    · exact .inl u.2.2
  by_cases j : visitAlt a t
  · exact .inl ((inverted a t e).2.1 j).2.2
  have k : sendAlt a t := by
    rcases c with u|u|u|u
    · contradiction
    · contradiction
    · exact (j u).elim
    · exact u
  exact .inr ⟨by rw [pulse,if_neg e,if_neg (show ¬enter a t from neq),if_neg j,if_pos k],((inverted a t e).2.2 k).2.2⟩

theorem firstSchedule (t : Mark) (s : ℕ) (hs : s<14) (ha : 7≤t.gap)
    (hb : t.gap<44) (win : offset s ≤ t.gap ∧ t.gap < offset (s+1)) :
    t.firstRate ≤ dormant s / 1024 := by
  rw [(schedule s hs).1,(schedule s hs).2.1] at win
  have tab : ∀ k<14, ∀ n<44, 7≤n → start k≤n ∧ n<start (k+1) →
      (((16*2^n+2048)/2049 - (2^n)/2049:ℕ):ℚ)/(15*2*(2:ℚ)^n) ≤ dormant k / 1024 := by
    decide +kernel
  unfold Mark.firstRate Mark.firstCap Mark.L
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact tab s hs _ hb ha win

theorem firstTrigger (v x : Path) (s n : ℕ) (hs : s<14)
    (win : offset s ≤ n ∧ n < offset (s+1)) (diff : v.1.val%16 ≠ x.1.val%16)
    (c : touch (edge v n) (edge x n)) :
    (Mark.mk n (edge v n).1 (edge v n).2).firstRate ≤ dormant s / 1024 := by
  have h := offLe (show s+1≤14 by omega)
  exact firstSchedule _ s hs (le_of_not_gt (fun z => quietTop v x z diff c)) (win.2.trans_le h) win

theorem nextDifferent (v x : Path) (n j : ℕ) (h : n+1+j<44)
    (gap : ∀ i, n < i → i<n+1+j → ¬touch (edge v i) (edge x i))
    (endHit : fires v x (n+1+j)) :
    child (edge v n) ≠ child (edge x n) := by
  intro e
  have k := nextMatch v x n (by omega) e
  by_cases y : j=0
  · subst j; exact endHit.1 k
  exact gap (n+1) (by omega) (by omega) (.inl k)

theorem boostedRate (v x : Path) (n j : ℕ) (h : n+1+j<44)
    (c : touch (edge v n) (edge x n))
    (gap : ∀ i, n < i → i<n+1+j → ¬touch (edge v i) (edge x i))
    (endHit : fires v x (n+1+j)) :
    (Mark.mk j (edge v (n+1+j)).1 (edge v (n+1+j)).2).rate ≤
      boost v x n * (if 11≤j then 1/4096 else 1/2048) := by
  have d := nextDifferent v x n j h gap endHit
  have u := shiftAt v x n (by omega)
  have r := sideRange (edge x n)
  simp only [Mark.rate,Mark.cap,Mark.L,Nat.cast_pow,Nat.cast_ofNat]
  rcases leftShift _ _ c d with e|⟨s,e⟩
  · have t := (back v x (n+1) j h _ (u.trans e) (by omega) endHit.1 endHit.2).2.2
    rw [if_pos r] at t
    exact t.trans (mul_le_mul_of_nonneg_right (by unfold boost; split <;> norm_num) (by split <;> norm_num))
  · have t := back v x (n+1) j h _ (u.trans e) (by omega) endHit.1 endHit.2
    have a := t.1
    rw [boost,if_pos ⟨by omega,s⟩]
    exact t.2.2.trans (mul_le_mul_of_nonneg_right (by split <;> norm_num) (by split <;> norm_num))

#print axioms firstTrigger
#print axioms boostedRate
end
end Short2755.Primary.Trio.Track
