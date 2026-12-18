import Alias29CoverSplitRole
import Alias29Balance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Finset Contacts Batch Paths Cover
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000

/-- The interior layers are numbered 2–31 when numbering failures from one. -/
def interior (j : ℕ) : Prop := 1 ≤ j ∧ j ≤ 30

def shape (j m : ℕ) : Occurrence := fun k n a r =>
  fullAt j k n a r ∧ ∃ xs,
    Complete (firstFrame k r j) (Event.tapes k a) (j+1) 11 xs ∧ xs.length = m

theorem capacity {j m : ℕ} {k : Fin 3} {n : ℕ} {a : Bucket n} {r : Ticket}
    (h : shape j m k n a r) :
    3 ≤ m ∧ m ≤ n+2 ∧ (m ≤ 11 → m ≤ n) := by
  obtain ⟨e,xs,t,rfl⟩ := h
  have u := roleUnique (f:=firstFrame k r j) (p:=Event.tapes k a) (t:=j+1) xs.get
    (fun i => (Band.Trail.after _ t _ (List.get_mem _ i)).1)
    (Band.injectLeft t) (Band.inject t)
  exact ⟨three t le_rfl e.1.2.2.2.1,by simpa using Fintype.card_le_of_injective _ u,
    fun z => by simpa using Fintype.card_le_of_injective _ (Cover.distinct t le_rfl z)⟩

/-- Existence of a complete cover with at most nine markers takes priority. -/
def short (j : ℕ) : Occurrence := fun k n a r => ∃ m ≤ 9, shape j m k n a r
def long (j : ℕ) : Occurrence := fun k n a r => fullAt j k n a r ∧ ¬short j k n a r

theorem longWitness {j : ℕ} {k : Fin 3} {n : ℕ} {a : Bucket n} {r : Ticket}
    (hj : interior j) (h : long j k n a r) :
    10 ≤ n ∧ ∃ m, 10 ≤ m ∧ m ≤ n+2 ∧ shape j m k n a r := by
  obtain ⟨xs,t,_⟩ := selectFull k h.1
  unfold interior at hj
  rw [min_eq_left (by omega : 11 ≤ 45-j)] at t
  have s : shape j xs.length k n a r := ⟨h.1,xs,t,rfl⟩
  have l : 10 ≤ xs.length := by
    by_contra w
    exact h.2 ⟨_,by omega,s⟩
  obtain ⟨_,u,v⟩ := capacity s
  exact ⟨by omega,_,l,u,s⟩

theorem gapShape {j : ℕ} {k : Fin 3} {n : ℕ} {a : Bucket n} {r : Ticket}
    (h : gapAt j k n a r) :
    ∃ y g xs ys, Split (firstFrame k r j) (Event.tapes k a) (j+1) y g xs ys ∧
      xs.length + ys.length ≤ n+2 := by
  obtain ⟨_,y,g,xs,ys,t⟩ := selectGap k h
  exact ⟨y,g,xs,ys,t,by simpa using t.length⟩

theorem fullSplit (j : ℕ) (k : Fin 3) (n : ℕ) :
    occurrenceCost (fullAt j) k n = occurrenceCost (short j) k n + occurrenceCost (long j) k n := by
  unfold occurrenceCost
  rw [←avgPlus]
  apply congrArg avg
  funext b
  rw [←mul_add,←avgPlus]
  apply congrArg (fun y => Load.unitCap k * avg y)
  funext x
  by_cases h : short j k n b x
  · have z := h
    obtain ⟨_,_,e⟩ := z
    simp [Masks.ind,long,h,e.1]
  simp [Masks.ind,long,h]

def inner (p : ℕ → Occurrence) : RawRates := fun k n =>
  ∑ j : Fin 44, if interior j.val then occurrenceCost (p j.val) k n else 0
def outer : RawRates := fun k n =>
  ∑ j : Fin 44, if interior j.val then 0 else occurrenceCost (deepAt j.val) k n

theorem split (k : Fin 3) (n : ℕ) :
    deepRate k n = inner short k n + inner long k n + inner gapAt k n + outer k n := by
  unfold deepRate inner outer
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : interior j.val
  · simp only [if_pos h,add_zero,splitDeep,fullSplit]
  simp [h]

theorem tiny (k : Fin 3) (n : ℕ) (hn : n ≤ 2) : deepRate k n = 0 := by
  have no (j : Fin 44) (a : Bucket n) (r : Ticket) : ¬deepAt j.val k n a r :=
    fun h => by have := needTriple k a r h; omega
  simp [deepRate,occurrenceCost,Masks.ind,no,avgConst]

theorem noLong (k : Fin 3) (n : ℕ) (hn : n < 10) : inner long k n = 0 := by
  apply sum_eq_zero
  intro j _
  split
  · rename_i h
    have no (a : Bucket n) (r : Ticket) : ¬long j.val k n a r :=
      fun e => (not_le.mpr hn) (longWitness h e).1
    simp [occurrenceCost,Masks.ind,no,avgConst]
  rfl
#print axioms split
#print axioms tiny
#print axioms noLong
#print axioms gapShape
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
