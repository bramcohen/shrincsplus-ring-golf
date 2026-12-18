import PulseFacts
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

instance pulsesFinite : Fintype Pulse :=
  Fintype.ofList [.none,.stay,.leave,.enter,.visit,.send] (by intro p;cases p <;> simp)
abbrev Tip := Option (Fin 3 × Bool)
abbrev Plan := (Fin 4 → Pulse) × Tip

def atD (p : Plan) (d : ℕ) := if h : d<4 then p.1 ⟨d,h⟩ else .none
def hasBit (e : Tip) := ∃ b, e=some (0,b)
def aliasAt (e : Tip) := ∃ y b, y≠(0:Fin 3) ∧ e=some (y,b)
def anyPulse (p : Plan) := ∃ d, atD p d ≠ .none
def affiliated (p : Plan) := sharing (atD p 0)
def involves (p : Plan) := anyPulse p ∨ aliasAt p.2
def tapRole (p : Plan) :=
  if affiliated p then Role.present else if involves p then Role.start else Role.idle

def validPlan (t : Fin 14) (p : Plan) :=
  (∀ d, sizeAt t ≤ d → atD p d = .none) ∧
  (∀ d, d+1< sizeAt t → (sharing (atD p (d+1)) ↔ feeds (atD p d))) ∧
  (∀ d e, d<e → atD p d ≠ .none → ¬foreignHit (atD p e)) ∧
  (t.val ≠ 13 → p.2=none) ∧
  (t.val = 13 → (hasBit p.2 ↔ feeds (atD p 1) ∨ full (atD p 1))) ∧
  (aliasAt p.2 → ¬anyPulse p)

def codeTip (x : Phys) (v : Path) : Tip :=
  let b := decide (lastBit v=lastBit (liftPath x))
  if exactEnd x v then some (0,b) else
  if lowPos v%256=wanted x%256 then some (1,b) else
  if lowPos v%256=other x%256 then some (2,b) else none

def plan (x : Phys) (v : Path) (t : Fin 14) : Plan :=
  (fun d => if d.val< sizeAt t then sigAt x v (offset t+d.val) else .none,
   if t.val=13 then codeTip x v else none)

variable (x : Phys) (v : Path) (t : Fin 14)
theorem localPulse (d : ℕ) (hd : d< sizeAt t) :
    atD (plan x v t) d = sigAt x v (offset t+d) := by
  have u := (sizeInfo t).2.1
  simp only [atD,dif_pos (show d<4 by omega),plan,if_pos hd]

theorem padPulse (d : ℕ) (hd : sizeAt t ≤ d) :
    atD (plan x v t) d = .none := by
  unfold atD;split
  · exact if_neg (not_lt.mpr hd)
  · rfl

theorem within (d : ℕ) (h : atD (plan x v t) d ≠ .none) : d< sizeAt t :=
  lt_of_not_ge (fun z => h (padPulse _ _ _ _ z))

theorem exactCode : hasBit (codeTip x v) ↔ exactEnd x v := by
  unfold hasBit codeTip
  split_ifs <;> simp_all

theorem aliasCode : aliasAt (codeTip x v) ↔ echo x v≠none := by
  unfold aliasAt codeTip echo
  split_ifs <;> simp <;> decide

theorem physicalMarked : anyPulse (plan x v t) ↔ markedIn x v t := by
  constructor
  · rintro ⟨d,h⟩
    have l := within _ _ _ _ h
    rw [localPulse _ _ _ _ l,atTouch] at h
    exact ⟨_,(localRange _ _).mpr l,h⟩
  · rintro ⟨n,h,a⟩
    have m : offset t+(n-offset t)=n := Nat.add_sub_of_le h.1
    have l := (localRange t (n-offset t)).mp (by rwa [m])
    exact ⟨_,by rw [localPulse _ _ _ _ l,atTouch,m];exact a⟩

theorem physicalAlias : aliasAt (plan x v t).2 ↔ t.val=13 ∧ echo x v≠none := by
  simp only [plan]
  split
  · rename_i h; rw [aliasCode];simp [h]
  · rename_i h; simp [aliasAt,h]

theorem physicalAff : affiliated (plan x v t) ↔ active x v t := by
  rw [affiliated,localPulse _ _ _ _ (by have := (sizeInfo t).1;omega),
    Nat.add_zero,atShare,active,if_pos t.isLt]

theorem physicalUse : involves (plan x v t) ↔ used x v t := by
  rw [involves,physicalMarked,physicalAlias,used]

theorem exactPair : exactEnd x v ↔ feeds (sigAt x v 42) ∨ full (sigAt x v 42) := by
  rw [exactEnd,wanted,preChild,preChild,preSibling,sigAt,(pulseFacts _ _).2.1,
    (pulseFacts _ _).2.2.1]

theorem validPhysical {seven : Bool} (h : ordinaryTarget x seven) : validPlan t (plan x v t) := by
  refine ⟨padPulse _ _ _,?_,?_,fun n => if_neg n,?_,?_⟩
  · intro d hd
    rw [localPulse _ _ _ _ hd,localPulse _ _ _ _ (show d< sizeAt t by omega),atShare,
      atFeeds _ _ _ (by have := (sizeInfo t).2.2.1;omega),Nat.add_assoc]
  · intro d e w a b
    have m := within _ _ _ d a
    have n := within _ _ _ e b.1
    rw [localPulse _ _ _ _ m,atTouch] at a
    rw [localPulse _ _ _ _ n,atForeign] at b
    exact noSecond _ _ _ _ _ t.isLt (Nat.le_add_right _ _)
      ((localRange t e).mpr n).2.1 (by omega) a b
  · intro eq
    have z : t=13 := Fin.ext eq
    subst t
    rw [localPulse _ _ _ _ (by decide : 1< sizeAt 13)]
    exact (exactCode x v).trans (exactPair x v)
  · rw [physicalAlias,physicalMarked]
    rintro ⟨e,w⟩ ⟨n,u,c⟩
    have m := u.1
    rw [e] at m
    change 41≤n at m
    exact w (noFinal v x n (by omega) u.2.2 c h.1 h.2.1)

#print axioms validPhysical
end
end Short2755.Primary.Trio.Track.Block
