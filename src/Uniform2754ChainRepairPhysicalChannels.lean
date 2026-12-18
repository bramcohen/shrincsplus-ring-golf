import Uniform2754ChainRepairPhysicalTelescope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid
variable {c : Account} {N : ℕ} {p : Lane} {u : Visit} {r : Run}

def Operation.directHits (u : Operation) (p : Lane) :=
  u.skipBit p .b+(u.skipBit p .c+u.skipBit p .d)-u.linked p

def directScale (s : ℕ) : ℚ := 1 / (if s=32 then 256 else 512)

def runPart (r : Run) : ℚ := if r=.dark then 1 else 1/(2:ℚ)^(r.finalBit-r.first)

def markPart (vs : List Visit) (p : Lane) : ℚ :=
  match vs with
  | [] => 1
  | u::_ => u.fee 1 (decide (p≠.none))

def usedPart (r : Run) (vs : List Visit) (p : Lane) : ℚ :=
  if r=.dark then markPart vs p else 1

theorem scaleEq (stop : s+4≤36) :
    (1 / (2:ℚ)^(directLag (s+4))) = directScale s := by
  unfold directScale directLag
  split
  · rename_i e;subst s;norm_num
  rw [min_eq_left (by omega : 9 ≤ 44-(s+4))]
  norm_num

theorem directEq {a : Operation} (stop : s+4≤36)
    (k : a≠.idle) (tags : a.tags=false) (yes : a.agrees p) :
    returnRate s p = directScale s ^ a.directHits p * (1/3:ℚ)^a.skipBit p .d := by
  have neq : p≠.a := fun h => k (yes.2 h)
  cases p <;> first | contradiction | simp [returnRate,factor,scaleEq stop,Operation.directHits,
    Operation.skipBit,Operation.linked,takeBit,k,tags]

theorem tagEq {a : Operation} (tag : a.tags=true) :
    factor p = directScale s ^ a.directHits p * (1/3:ℚ)^a.skipBit p .d := by
  have k : a≠.idle := by rintro rfl;contradiction
  cases p <;> simp [factor,Operation.directHits,Operation.skipBit,Operation.linked,takeBit,k,tag]

theorem channelEq {vs : List Visit} (stop : s+4≤36) (a : (view r vs).agrees p) :
    oneRate s r vs p =
      runPart r * usedPart r vs p * directScale s ^ (view r vs).directHits p *
        (1/3:ℚ)^(view r vs).skipBit p .d := by
  rw [mul_assoc _ (directScale _ ^ _)]
  by_cases d : r=.dark
  · subst r
    cases vs with
    | nil =>
      simp [oneRate,runPart,usedPart,markPart,view,Operation.skipBit,Operation.directHits,takeBit]
    | cons y ys =>
      have q : (view .dark (y::ys)).tags=true := by simp only [view,if_true];split <;> rfl
      rw [←tagEq q]
      simp [oneRate,markRate,runPart,usedPart,markPart]
  have k : view r vs≠.idle := by simp only [view,if_neg d];split_ifs <;> decide
  have t : (view r vs).tags=false := by simp only [view,if_neg d];split_ifs <;> rfl
  rw [←directEq stop k t a]
  simp [oneRate,d,runPart,runRate,usedPart]

#print axioms channelEq
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

