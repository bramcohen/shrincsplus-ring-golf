import Uniform2752NonceRelatedUpper
import SignLogStartupRoot2752

/-! NonceAwayEligibility2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Compiler
open CappedWriter (Trial size)
open Uniform2752.Reader.PM
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (threeWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept OrdinaryRows)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (input result)
open _root_.Alias29.U2752.LogHeap.Logical (Inputs Heap)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (Won)
open _root_.Alias29.U2754.Images
open ReaderService (TicketRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book


namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l : Receipt}
  {w : Trial Empty} {m : Message} {z : Signature size} {q : TicketRow.Key}
open Uniform2752.Reader.PlaceLayers (layerLeaves)
open _root_.Alias29.U2752.Signer.Scan.Top.Mem.SignerHeap (topFields inputLeaves)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch ReturnedOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut Search)

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (request_low)
open Short2755.Primary.RootGame.FitsCert (P)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Reader.PlaceLayers (cls)
open _root_.Alias29.Images.Tree (seed128)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (FirstTrial firstHash_off firstHash)

open Uniform2752.Reader.PlaceLayers (allTrees)
open Uniform2752.Reader.Program (queryList)
open TopReplay (mixed Scheduled)
attribute [local irreducible] allTrees

variable {raw : RawTable} {p : P} {h g H G : Hash}

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (root_common scan_common qall_leaves_common)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (firstPaid)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (SearchPublic)
open Uniform2752.GiveUp.Phys (selectPhys_some)

variable {x : Paid}

theorem PublicEligible.move (ex : PublicEligible raw h x)
    (leaves : evalWithAnswerFn (mixed raw h) (layerLeaves 0 3 0) =
      evalWithAnswerFn (mixed raw g) (layerLeaves 0 3 0))
    (sched : ∀ {H}, Scheduled raw h H → Scheduled raw g H)
    (same : ∀ q, SearchPublic q → h q = g q) :
    ∃ y : Paid, y.p = x.p ∧ EligiblePaid raw g y ∧
      (result x .ht0).2.2 = (result y .ht0).2.2 := by
  obtain ⟨lv,cx,sx,dx⟩ := ex.2
  let b : Hash := fun q => if DirectGate.Direct q then g q else x.h q
  have untouched (q : Query) (away : ∀ p, Away p q) : b q = x.h q := by
    dsimp only [b]
    split
    · rename_i dir
      exact (same q ⟨dir,away⟩).symm.trans (dx q ⟨dir,away⟩).symm
    · rfl
  have off (q : Query) (ok : SignerLog.Scan.TargetStages.common q) : b q = x.h q :=
    untouched q (by intro p; unfold Away; rw [ok.2]; simp)
  have top : evalWithAnswerFn b (Top.root Top.scanFull x.sk) = some x.roots :=
    (LostBound.eval_eq_of_qall _ _ (root_common x.sk) off).trans x.top
  obtain ⟨y,key,_,hash,_,_,_,_,place,_,bank⟩ :=
    firstPaid x.m (a := x.a) top (selectPhys_some x.selected).1
  have agree (q : Query) (ok : SignerLog.Scan.TargetStages.common q) : y.h q = x.h q := by
    rw [hash]
    exact (firstHash_off ok.1).trans (off q ok)
  have leaf : evalWithAnswerFn y.h (Top.leaves y.sk) = evalWithAnswerFn x.h (Top.leaves x.sk) := by
    rw [key]
    exact LostBound.eval_eq_of_qall _ _ (qall_leaves_common x.sk) agree
  have pass : evalWithAnswerFn x.h (Top.fullPass (inputLeaves x.h x.sk)) =
      evalWithAnswerFn y.h (Top.fullPass (inputLeaves y.h y.sk)) := by
    unfold inputLeaves
    rw [leaf]
    exact LostBound.eval_eq_of_qall _ _ (Top.scan_queries scan_common _) (fun q ok => (agree q ok).symm)
  have cy : TopReplay.CoeffAt y.sk raw y.h := by
    rw [key,hash]
    intro c
    let q := request (seed128 x.sk) c
    have tag : q.2.toNat % 256 = 1 := request_low _ _
    have no : ¬ DirectGate.Direct q := fun dir => by
      have t := dir.2.1
      rw [tag] at t
      exact absurd t (by decide)
    refine (firstHash_off (lowAway q (by rw [tag]; decide))).trans ?_
    change b q = _
    rw [show b q = x.h q from if_neg no]
    exact cx c
  have sy : Scheduled raw h y.h := by
    intro q mem k ck
    have no : ¬ DirectGate.Direct q := fun dir => by
      have eq := dir.2.2
      rw [ck] at eq
      contradiction
    rw [hash]
    exact (firstHash_off (chainAway ck)).trans
      ((show b q = x.h q from if_neg no).trans (sx q mem k ck))
  have dy (q : Query) (dir : DirectGate.Direct q) : y.h q = g q := by
    rw [hash]
    exact (firstHash_off (lowAway q (byteAway dir.2.1))).trans (show b q = g q from if_pos dir)
  have pub (q : Query) (ok : SearchPublic q) : y.h q = x.h q :=
    (dy q ok.1).trans ((same q ok).symm.trans (dx q ok).symm)
  obtain ⟨d,e,_,_,steps,_,_,launch⟩ := LogCap.BootProof.physicalLaunchGoal y bank
  obtain ⟨⟨u,cut⟩,carry⟩ := ex.publicRing place.symm cy sy pass pub launch (.steps steps (.next rfl))
  exact ⟨y,place,⟨⟨d,e,u,launch,cut⟩,leaf.trans (lv.trans leaves),cy,sched sy,dy⟩,carry⟩

theorem EligiblePaid.moveAway (ex : EligiblePaid raw h x) (rel : RelatedUpper raw p h g) :
    ∃ y : Paid, y.p = x.p ∧ EligiblePaid raw g y ∧
      (result x .ht0).2.2 = (result y .ht0).2.2 :=
  ex.toPublic.move rel.leaves (fun {_} => rel.scheduled) (fun q ok => rel.2 q ok.1 (ok.2 p))

theorem publicCarry_iff (raw : RawTable) (h : Hash) (p : P) (c : ℕ) :
    (∃ x : Paid, x.p = p ∧ PublicEligible raw h x ∧ (result x .ht0).2.2 = c) ↔
      (∃ x : Paid, x.p = p ∧ EligiblePaid raw h x ∧ (result x .ht0).2.2 = c) := by
  constructor
  · rintro ⟨x,place,ex,carry⟩
    obtain ⟨y,pos,ey,eq⟩ := ex.move (g := h) rfl (fun {_} h => h) (fun _ _ => rfl)
    exact ⟨y,pos.trans place,ey,eq.symm.trans carry⟩
  · rintro ⟨x,place,ex,carry⟩
    exact ⟨x,place,ex.toPublic,carry⟩

#print axioms PublicEligible.move
#print axioms EligiblePaid.moveAway
#print axioms publicCarry_iff
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
