import Uniform2754OrdinaryHistoryProbeHybrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (r : Ticket) (D : Finset Atom)
def slotSafe (i : Fin 11) (x : Site) (v : Bits 4) (z : Fin (radix i.val)) :=
  ∀ d : Fin 4, let t := 4*i.val+d.val
    safeTurn k r D t (through x v d.val) (v d) (digitAt _ z t)

def passesBlock (a : Ticket) (i : Fin 11) :=
  let c := (draw k a).1
  slotSafe k r D i ((routeOf k c).site (4*i.val)) (letter k i c) ((draw k a).2.1 i)

theorem passIff (a : Ticket) (i : Fin 11) :
    passesBlock k r D a i ↔
    noRankHit k r D (routeOf k (draw k a).1) i ((draw k a).2.1 i) := by
  apply forall_congr'
  intro d
  dsimp only
  rw [letterDir k i _ d,throughEq k i _ d.val (by omega)]

def smooth (w : ℚ) : Factors where
  block i x v z := if slotSafe k r D i x v z then 1 else w
  last x y := if endSafe k r D (PhysicalRanks.realize x y) then 1 else w

theorem smoothAmount (w : ℚ) (a : Ticket) :
    (smooth k r D w).amount k a =
    (∏ i,if passesBlock k r D a i then 1 else w) *
    (if endSafe k r D (Event.terminal k a) then 1 else w) := by
  unfold Factors.amount Factors.factorsAt smooth
  dsimp only
  rw [sameEnd]
  rfl

theorem smoothIff (j : ℕ) (a : Ticket) (valid : ∀ z ∈ D,allowedAtom z) :
    ((∀ i,passesBlock k r D a i) ∧ endSafe k r D (Event.terminal k a)) ↔
    (∀ z ∈ D,¬fires k j r a z) := by
  simp_rw [passIff]
  rw [←wordSlots,onTicket,rowIff _ _ _ _ _ valid]

theorem silence (j : ℕ) (a : Ticket) (valid : ∀ z ∈ D,allowedAtom z) :
    (smooth k r D 0).amount k a = Masks.ind (∀ z ∈ D,¬fires k j r a z) := by
  rw [smoothAmount,←smoothIff k r D j a valid]
  change (∏ i,Masks.ind (passesBlock k r D a i)) * Masks.ind _ = _
  rw [←Masks.allProduct]
  simp only [Masks.ind]
  split_ifs <;> simp_all

def Factors.times (F G : Factors) : Factors where
  block i x v z := F.block i x v z * G.block i x v z
  last x y := F.last x y * G.last x y

theorem Factors.timesEq (F G : Factors) (a : Ticket) :
    (F.times G).amount k a = F.amount k a * G.amount k a := by
  unfold Factors.amount Factors.factorsAt Factors.times
  dsimp only
  rw [prod_mul_distrib]
  ring

#print axioms smoothIff
#print axioms silence
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
