import AtomRoles
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
attribute [local irreducible] edge lowPos lastBit

def sharing (p : Pulse) := p=.stay ∨ p=.leave
def feeds (p : Pulse) := p=.stay ∨ p=.enter
def full (p : Pulse) := p=.leave ∨ p=.visit
def offers (p : Pulse) := p=.stay ∨ p=.send
def foreignHit (p : Pulse) := p≠.none ∧ ¬sharing p

theorem disjointBits (t : Token) : child t ≠ sibling t := by
  unfold child sibling
  omega

theorem pulseFacts (a t : Token) :
    (sharing (pulse a t) ↔ a.1=t.1) ∧ (feeds (pulse a t) ↔ child a=child t) ∧
    (full (pulse a t) ↔ child a=sibling t) ∧ (offers (pulse a t) ↔ sibling a=sibling t) := by
  have dc := disjointBits t
  have da := disjointBits a
  have c : child a=child t → sibling a=sibling t → a.1=t.1 := by
    intro h b
    by_contra z
    have r := inverted a t z
    have f := (r.1 h).2.1
    have g := (r.2.2 b).2.1
    omega
  unfold pulse
  by_cases s : a.1=t.1
  · rw [if_pos s]
    rcases shared _ _ s with ⟨eq,x,y⟩|⟨ne,x,_⟩
    · simp [eq,x,y,sharing,feeds,full,offers,s,dc]
    · have g : sibling a≠sibling t := fun e => da (x.trans e.symm)
      simp [ne,x,sharing,feeds,full,offers,s,Ne.symm dc,g]
  rw [if_neg s]
  unfold enter visitAlt sendAlt
  split
  · rename_i h
    have g : sibling a ≠ sibling t := fun z => s (c h z)
    simp [sharing,feeds,full,offers,s,h,dc,g]
  split
  · rename_i h
    have g : sibling a≠sibling t := fun e => da (h.trans e.symm)
    simp [sharing,feeds,full,offers,s,h,Ne.symm dc,g]
  split <;> simp_all [sharing,feeds,full,offers]

def sigAt (x : Phys) (v : Path) (n : ℕ) := pulse (edge v n) (edge (liftPath x) n)

theorem atShare (x : Phys) (v : Path) (n : ℕ) :
    sharing (sigAt x v n) ↔ sameParent x v n := (pulseFacts _ _).1
theorem atFeeds (x : Phys) (v : Path) (n : ℕ) (h : n+1≤44) :
    feeds (sigAt x v n) ↔ sameParent x v (n+1) :=
  (pulseFacts _ _).2.1.trans (equalParent _ _ _ h).symm
theorem atTouch (x : Phys) (v : Path) (n : ℕ) :
    sigAt x v n ≠ .none ↔ touch (edge v n) (edge (liftPath x) n) := by
  rw [sigAt,Ne,silent,not_not]
theorem atForeign (x : Phys) (v : Path) (n : ℕ) :
    foreignHit (sigAt x v n) ↔ fires v (liftPath x) n := by
  rw [foreignHit,atTouch,atShare,and_comm]; rfl

theorem rangeStage (s n : ℕ) (h : s<14) (u : rangeAt s n) : stage n=s := by
  have e := (containsStage n (by have := u.2.2;omega)).2
  by_contra p
  rcases lt_or_gt_of_ne p with l|l
  · have q : offset (stage n+1) ≤ offset s := sum_le_sum_of_subset (range_mono l)
    exact (e.2.trans_le (q.trans u.1)).false
  · have q : offset (s+1) ≤ offset (stage n) := sum_le_sum_of_subset (range_mono l)
    exact (u.2.1.trans_le (q.trans e.1)).false

def sizeAt (t : Fin 14) := if t.val=13 then 2 else width 16 t
theorem sizeInfo (t : Fin 14) :
    2≤ sizeAt t ∧ sizeAt t≤4 ∧ offset t + sizeAt t ≤43 ∧
    (t.val≠13 → offset t+sizeAt t=offset (t.val+1)) ∧
    row (slotAt t)=t.val := by
  exact (by decide +kernel : ∀ t : Fin 14, 2≤ sizeAt t ∧ sizeAt t≤4 ∧
    offset t + sizeAt t ≤43 ∧ (t.val≠13 → offset t+sizeAt t=offset (t.val+1)) ∧
    row (slotAt t)=t.val) t
theorem localRange (t : Fin 14) (d : ℕ) :
    rangeAt t (offset t+d) ↔ d< sizeAt t := by
  have u := (sizeInfo t).2.2
  by_cases h : t.val=13
  · have m : t=13 := Fin.ext h
    subst t
    change (41≤41+d ∧ 41+d<44 ∧ 41+d<43) ↔ d<2
    omega
  rw [rangeAt,←u.2.1 h];omega
#print axioms pulseFacts
#print axioms localRange
end
end Short2755.Primary.Trio.Track.Block
