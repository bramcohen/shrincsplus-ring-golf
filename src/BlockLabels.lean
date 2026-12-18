import ProgramPrice
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit echo

def rangeAt (s n : ℕ) := offset s ≤ n ∧ n < offset (s+1) ∧ n < 43

def sameParent (x : Phys) (v : Path) (n : ℕ) :=
  (edge v n).1=(edge (liftPath x) n).1

def active (x : Phys) (v : Path) (s : ℕ) : Prop :=
  if s<14 then sameParent x v (offset s) else alignedBit x (lastBit (liftPath x)) v

def markedIn (x : Phys) (v : Path) (s : ℕ) : Prop :=
  ∃ n, rangeAt s n ∧ touch (edge v n) (edge (liftPath x) n)

def used (x : Phys) (v : Path) (s : ℕ) :=
  markedIn x v s ∨ (s=13 ∧ echo x v ≠ none)

def triggered (x : Phys) (v : Path) (s : ℕ) := used x v s ∧ ¬active x v s
def left (x : Phys) (v : Path) (s : ℕ) := used x v s ∧ ¬active x v (s+1)

theorem startIn (s : ℕ) (h : s<14) : rangeAt s (offset s) := by
  have u := offLe (show s+1≤14 by omega)
  have k := (schedule s h).2.2
  rw [nextOffset] at u
  unfold rangeAt
  rw [nextOffset]
  omega

theorem startUsed (x : Phys) (v : Path) (s : ℕ) (h : s<14) :
    active x v s → used x v s := by
  rw [active,if_pos h]
  exact fun eq => .inl ⟨_,startIn _ h,.inl eq⟩

theorem endUsed (x : Phys) (v : Path) (s : ℕ) (h : s<14) :
    active x v (s+1) → used x v s := by
  rw [active]
  split
  · rename_i k
    intro z
    have b := (startIn _ k).2.2
    have a := (startIn _ h).2.1
    left
    refine ⟨offset (s+1)-1,⟨by omega,by omega,by omega⟩,.inr (.inl ?_)⟩
    apply (equalParent _ _ _ (by omega)).mp
    rw [show offset (s+1)-1+1=offset (s+1) by omega]
    exact z
  · rename_i k
    intro z
    have t : s=13 := by omega
    subst s
    by_cases e : exactEnd x v
    · left
      refine ⟨42,?_,?_⟩
      · unfold rangeAt
        rw [(schedule _ h).1,(schedule _ h).2.1]
        decide
      · rw [exactEnd,wanted,preChild,preChild,preSibling] at e
        exact .inr (e.imp_right Or.inl)
    · right
      refine ⟨rfl,?_⟩
      rw [echo,if_neg e,if_pos z.1]
      simp

theorem firstForeign (x : Phys) (v : Path) (s : ℕ) (hs : s<14)
    (involved : markedIn x v s) (d : ¬active x v s) :
    ∃ n, rangeAt s n ∧ fires v (liftPath x) n := by
  let n := Nat.find involved
  have z : rangeAt s n ∧ touch (edge v n) (edge (liftPath x) n) := Nat.find_spec involved
  refine ⟨n,z.1,?_,z.2⟩
  intro e
  have a := z.1.1
  have b := z.1.2
  by_cases k : n=offset s
  · rw [active,if_pos hs] at d
    rw [k] at e
    exact d e
  have u : child (edge v (n-1))=child (edge (liftPath x) (n-1)) := by
    apply (equalParent _ _ _ (by omega)).mp
    rwa [show n-1+1=n by omega]
  exact Nat.find_min involved (show n-1<n by omega)
    ⟨⟨by omega,by omega,by omega⟩,.inr (.inl u)⟩

theorem recentQuiet (x : Phys) (v : Path) (r s : ℕ) (lt : r < s) (hs : s<14)
    (prev : used x v r) (now : triggered x v s) (young : s-r≤2) :
    s=13 ∧ echo x v ≠ none := by
  obtain ⟨involved,a⟩ := now
  rcases involved with t|t
  · obtain ⟨n,b,f⟩ := firstForeign x v s hs t a
    rcases prev with ⟨m,c,d⟩|⟨e,_⟩
    · have k : offset (r+1) ≤ offset s := sum_le_sum_of_subset (range_mono lt)
      have mlt := c.2.1.trans_le (k.trans b.1)
      have q : m+1+(n-m-1)=n := by omega
      exact (earlyAges v (liftPath x) r s m (n-m-1) lt hs ⟨c.1,c.2.1⟩
        (by rw [q];exact ⟨b.1,b.2.1⟩) young d (by rwa [q])).elim
    · omega
  · exact t

theorem cooldown (x : Phys) (v : Path) (seven : Bool) (h : ordinaryTarget x seven)
    (r s : ℕ) (lt : r < s) (hs : s<14) (prev : used x v r) (now : triggered x v s) :
    3 ≤ s-r ∨ s=13 ∧ s-r=2 := by
  by_cases k : 3 ≤ s-r
  · exact .inl k
  obtain ⟨e,q⟩ := recentQuiet x v r s lt hs prev now (by omega)
  refine .inr ⟨e,?_⟩
  by_contra ne
  have u : r=12 := by omega
  subst r
  rcases prev with ⟨n,c,d⟩|⟨z,_⟩
  · have a := c.1
    rw [(schedule 12 (by decide)).1] at a
    change 38 ≤ n at a
    exact q (noFinal v x n (by omega) c.2.2 d h.1 h.2.1)
  · omega

#print axioms startUsed
#print axioms endUsed
#print axioms cooldown
end
end Short2755.Primary.Trio.Track.Block
