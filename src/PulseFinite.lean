import PulseKernel
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000


def touched (p : Plan) := ∃ d : Fin 4, p.1 d ≠ .none

def shortValid (t : Fin 14) (p : Plan) :=
  (∀ d : Fin 4, sizeAt t ≤ d.val → p.1 d = .none) ∧
  (∀ d : Fin 4, d.val+1 < sizeAt t → (sharing (atD p (d.val+1)) ↔ feeds (p.1 d))) ∧
  (∀ d e : Fin 4, d.val<e.val → p.1 d ≠ .none → ¬foreignHit (p.1 e)) ∧
  (t.val ≠ 13 → p.2=none) ∧
  (t.val = 13 → (hasBit p.2 ↔ feeds (atD p 1) ∨ full (atD p 1))) ∧
  (aliasAt p.2 → ¬touched p)

def shortRole (p : Plan) :=
  if sharing (p.1 0) then Role.present else if touched p ∨ aliasAt p.2 then Role.start else Role.idle

theorem inFour (p : Plan) (d : Fin 4) : atD p d.val=p.1 d := by rw [atD,dif_pos d.isLt]
theorem toTouch (p : Plan) : anyPulse p ↔ touched p := by
  constructor
  · rintro ⟨d,h⟩
    rw [atD] at h
    split at h
    · exact ⟨_,h⟩
    · contradiction
  · rintro ⟨d,h⟩
    exact ⟨d.val,by rw [inFour];exact h⟩

theorem checkShort (t : Fin 14) (p : Plan) : validPlan t p ↔ shortValid t p := by
  unfold validPlan shortValid
  rw [toTouch]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))
  · constructor
    · intro h d e
      rw [←inFour];exact h _ e
    · intro h d e
      rw [atD];split
      · exact h _ e
      · rfl
  · constructor
    · intro h d e
      rw [←inFour];exact h _ e
    · intro h d e
      have m : d<4 := by have := (sizeInfo t).2.1;omega
      have z := h ⟨d,m⟩ e
      rw [show atD p d=p.1 ⟨d,m⟩ by rw [atD,dif_pos m]]
      exact z
  · constructor
    · intro h d e l
      rw [←inFour,←inFour]
      exact h _ _ l
    · intro h d e l
      by_cases v : e<4
      · have w : d<4 := by omega
        rw [atD,atD,dif_pos w,dif_pos v]
        exact h ⟨_,w⟩ ⟨_,v⟩ l
      rw [show atD p e=.none by rw [atD,dif_neg v]]
      simp [foreignHit]

def playSet (t : Fin 14) (r : Role) := univ.filter fun p : Plan =>
  shortValid t p ∧ shortRole p=r ∧ (r=.start → 2≤t.val)

theorem plays (t : Fin 14) (r : Role) (p : Plan) : p∈playSet t r ↔ validRole t r p := by
  have e : tapRole p=shortRole p := by
    rw [tapRole,affiliated,involves,toTouch,show atD p 0=p.1 0 from inFour p 0]
    unfold shortRole;split_ifs <;> simp_all
  rw [playSet,mem_filter,validRole,checkShort,e]
  simp

#print axioms plays
end
end Short2755.Primary.Trio.Track.Block
