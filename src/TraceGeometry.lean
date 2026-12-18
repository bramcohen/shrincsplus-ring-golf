import Signal
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem before {r d : ℕ} (hr : r<14) (hd : d<width 16 r) (h : ¬(r=13 ∧ d=2)) :
    offset r+d < 43 := by
  by_cases e : r=13
  · subst r
    have v:=endOffset
    rw [show 14 = 13+1 by rfl,nextOffset] at v
    change offset 13 + 3 = 44 at v
    change d < 3 at hd
    omega
  have a : offset (r+1) ≤ offset 13 :=
    sum_le_sum_of_subset (range_mono (by omega : r+1 ≤ 13))
  rw [nextOffset] at a
  have v:=endOffset
  rw [show 14 = 13+1 by rfl,nextOffset] at v
  change offset 13 + 3 = 44 at v
  omega

theorem pairRead (v : Path) {r d : ℕ} (hr : r<14) (hd : d<width 16 r) (h : ¬(r=13 ∧ d=2)) :
    pos 16 (tag v 0) r (d+1) = child (edge v (offset r+d)) ∧
    Rank.endpoint 16 v r d = sibling (edge v (offset r+d)) := by
  have w : ¬(r=13 ∧ d+1=width 16 r) := by
    rintro ⟨rfl,e⟩
    change d+1=3 at e
    omega
  change step 16 r d (pos 16 (tag v 0) r d) (Whole2049.bit (tag v 0) (code 16 r) d) = _ ∧ _
  unfold Rank.endpoint RootPrice.sib
  rw [actual _ _ _ hr hd,wireBit _ hr hd]
  simp only [step,if_neg w,child,sibling,edge,and_self]

def finishAt (v : Path) := pos 16 (tag v 0) 13 3

theorem endRead (v : Path) : finishAt v = (2*lowPos v+lastBit v)%512 ∧
    Rank.endpoint 16 v 13 2 = (2*lowPos v+(1-lastBit v))%512 := ⟨rfl,rfl⟩

theorem lastSmall (v : Path) : lastBit v < 2 := Nat.mod_lt _ (by decide)

theorem endMoves {x : Phys} {v w : Path} (eq : trace x v = trace x w)
    (h : finishAt v = Rank.endpoint 16 (liftPath x) 13 2 ∨
         Rank.endpoint 16 v 13 2 = Rank.endpoint 16 (liftPath x) 13 2 ∨
         finishAt v = finishAt (liftPath x)) :
    finishAt v=finishAt w ∧ Rank.endpoint 16 v 13 2 = Rank.endpoint 16 w 13 2 := by
  rw [(endRead v).1,(endRead v).2,(endRead (liftPath x)).1,(endRead (liftPath x)).2] at h
  have ha := lastSmall v
  have hb := lastSmall (liftPath x)
  have near : nearEnd x v := by
    left
    unfold wanted
    omega
  have pair := lastEq eq near
  rw [(endRead v).1,(endRead v).2,(endRead w).1,(endRead w).2]
  omega

theorem keepVisit {x : Phys} {v w : Path} (eq : trace x v = trace x w)
    {r d : ℕ} (hr : r<14) (hd : d<width 16 r)
    (h : pos 16 (tag v 0) r (d+1)=Rank.endpoint 16 (liftPath x) r d) :
    pos 16 (tag w 0) r (d+1)=Rank.endpoint 16 (liftPath x) r d := by
  by_cases e : r=13 ∧ d=2
  · obtain ⟨rfl,rfl⟩ := e
    exact (endMoves eq (.inl h)).1.symm.trans h
  rw [(pairRead v hr hd e).1,(pairRead (liftPath x) hr hd e).2] at h
  have a := tapEq eq _ (.inl ⟨before hr hd e,.inr (.inr (.inl h))⟩)
  rw [(pairRead w hr hd e).1,(pairRead (liftPath x) hr hd e).2,←a]
  exact h

theorem keepSend {x : Phys} {v w : Path} (eq : trace x v = trace x w)
    {r d : ℕ} (hr : r<14) (hd : d<width 16 r)
    (h : Rank.endpoint 16 v r d=Rank.endpoint 16 (liftPath x) r d) :
    Rank.endpoint 16 w r d=Rank.endpoint 16 (liftPath x) r d := by
  by_cases e : r=13 ∧ d=2
  · obtain ⟨rfl,rfl⟩ := e
    exact (endMoves eq (.inr (.inl h))).2.symm.trans h
  rw [(pairRead v hr hd e).2,(pairRead (liftPath x) hr hd e).2] at h
  have a := tapEq eq _ (.inl ⟨before hr hd e,.inr (.inr (.inr h))⟩)
  rw [(pairRead w hr hd e).2,(pairRead (liftPath x) hr hd e).2,←a]
  exact h
#print axioms keepVisit
#print axioms keepSend
end
end Short2755.Primary.Trio.Track
