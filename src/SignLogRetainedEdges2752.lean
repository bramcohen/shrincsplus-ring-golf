import SignLogRetainedSlots2752

/-! See SignLogRetainedEdges2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}
open Verifier.PathBudget (width start repeats handoff)
open PathWire (slot topCount ownerStart owner ownerNode lowerNode topNode)
variable {j : Fin 36} {m : ℕ}
open Verifier.Reference.Selected (Label pairAt Owner Fold)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Keygen.RootPackets (Pair)
variable {r : Retained x d w z s i} {g : Fin 5} {R : ℕ → BitVec 128}
  {dir kind tree H : Word} {n loc : ℕ}

def MatchedAt (r : Retained x d w z s i) (g : Fin 5) (R : ℕ → BitVec 128) : Prop :=
  ∀ m, m < width (profileIndex r.a) g → ∀ j : Fin 36,
    j.val = (Verifier.PathBudget.start (profileIndex r.a) g).val + m →
    (R m).toNat % 2^120 % Wire.pathMod (profileIndex r.a) j =
      r.physical g m % 2^120 % Wire.pathMod (profileIndex r.a) j

def rawPair (r : Retained x d w z s i) (g : Fin 5) (R : ℕ → BitVec 128)
    (dir : Word) (m : ℕ) : Pair :=
  Verifier.Last.ordered (dir >>> m) (R m) (BitVec.ofNat 128 (r.physical g m))

def OwnerMade (r : Retained x d w z s i) (R : ℕ → BitVec 128) (loc : ℕ) (dir : Word) : Prop :=
  ∀ m, m < repeats (profileIndex r.a) 0 →
    let p := rawPair r 0 R dir m
    R (m+1) = PathMerge.parent (x.h (PathMerge.circuit 6 0 loc
      ((dir >>> m).toNat / 2) m 0 (p.1.setWidth 129) (p.2.setWidth 129)).query)

def TreeMade (r : Retained x d w z s i) (g : Fin 5) (R : ℕ → BitVec 128)
    (kind tree dir H : Word) : Prop :=
  ∀ m, m < repeats (profileIndex r.a) g →
    R (m+1) = PathMerge.parent (x.h (mkQuery 1 le_rfl
      (Verifier.PathFold.words kind tree (dir >>> m) (H + BitVec.ofNat 64 m)
        (rawPair r g R dir m))))

theorem groupCounts : ∀ (k : Fin 4) (g : Fin 5), repeats k g ≤ width k g := by decide +kernel

theorem lastCount : ∀ (k g : Fin 4), repeats k g.castSucc < width k g.castSucc := by decide +kernel

theorem slotStep {k : Fin 4}
    (sum : m + (n+1) = repeats k g)
    (pos : j.val = (Verifier.PathBudget.start k g).val + m) (more : 0 < n) :
    (j+1).val = (Verifier.PathBudget.start k g).val + (m+1) := by
  have room := Verifier.PathBudget.room k g
  rw [Fin.val_add,show (1 : Fin 36).val = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
  omega

theorem shiftStep (d : Word) (m : ℕ) : (d >>> m) >>> (1:ℕ) = d >>> (m+1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_succ]

theorem MatchedAt.read (hits : MatchedAt r g R) (dir : Word)
    (hm : m < width (profileIndex r.a) g)
    (pos : j.val = (Verifier.PathBudget.start (profileIndex r.a) g).val + m) :
    Label (profileIndex r.a) r.o j (R m) ∧
      pairAt r.o j (dir >>> m) (R m) = rawPair r g R dir m := by
  unfold Label pairAt
  rw [r.slotValue g hm pos]
  exact ⟨hits m hm j pos,rfl⟩

theorem MatchedAt.handoffRead {l : Fin 4} (hits : MatchedAt r l.castSucc R) (dir : Word) :
    let k := profileIndex r.a
    let n := repeats k l.castSucc
    Label k r.o (handoff k l) (R n) ∧
      pairAt r.o (handoff k l) (dir >>> n) (R n) = rawPair r l.castSucc R dir n :=
  hits.read dir (lastCount _ l) rfl

theorem OwnerMade.suffix (made : OwnerMade r R loc dir) (hits : MatchedAt r 0 R)
    (sum : m + n = repeats (profileIndex r.a) 0)
    (pos : 0 < n → j.val = (Verifier.PathBudget.start (profileIndex r.a) 0).val + m) :
    Owner x.h (profileIndex r.a) r.o loc n j (dir >>> m) (R m)
      (R (repeats (profileIndex r.a) 0)) := by
  induction n generalizing m j with
  | zero =>
    change R m = _
    exact congrArg R sum
  | succ n ih =>
    have here := pos (by omega)
    have lt : m < repeats (profileIndex r.a) 0 := by omega
    obtain ⟨label,pair⟩ := hits.read dir (lt_of_lt_of_le lt (groupCounts _ _)) here
    have base : ∀ k : Fin 4, (Verifier.PathBudget.start k 0).val = 0 := by decide +kernel
    have jm : j.val = m := by rw [here,base,Nat.zero_add]
    rw [Owner]
    refine ⟨label,?_⟩
    try dsimp only
    rw [pair,jm,shiftStep,← made m lt]
    exact ih (m := m+1) (by omega) (slotStep sum here)

theorem TreeMade.suffix (made : TreeMade r g R kind tree dir H) (hits : MatchedAt r g R)
    (sum : m + n = repeats (profileIndex r.a) g)
    (pos : 0 < n → j.val = (Verifier.PathBudget.start (profileIndex r.a) g).val + m) :
    Fold x.h (profileIndex r.a) r.o kind tree n j (dir >>> m) (H + BitVec.ofNat 64 m)
      (R m) (R (repeats (profileIndex r.a) g)) := by
  induction n generalizing m j with
  | zero =>
    change R m = _
    exact congrArg R sum
  | succ n ih =>
    have here := pos (by omega)
    have lt : m < repeats (profileIndex r.a) g := by omega
    obtain ⟨label,pair⟩ := hits.read dir (lt_of_lt_of_le lt (groupCounts _ _)) here
    have plus : H + BitVec.ofNat 64 m + 1 = H + BitVec.ofNat 64 (m+1) := by
      rw [BitVec.ofNat_add,BitVec.add_assoc]
      try rfl
    rw [Fold]
    refine ⟨label,?_⟩
    rw [pair,shiftStep,plus,← made m lt]
    exact ih (m := m+1) (by omega) (slotStep sum here)

#print axioms MatchedAt
#print axioms rawPair
#print axioms OwnerMade
#print axioms TreeMade

#print axioms groupCounts
#print axioms lastCount
#print axioms slotStep
#print axioms shiftStep
#print axioms MatchedAt.read
#print axioms MatchedAt.handoffRead
#print axioms OwnerMade.suffix
#print axioms TreeMade.suffix
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
