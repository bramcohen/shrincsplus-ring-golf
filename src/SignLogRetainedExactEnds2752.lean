import SignLogRetainedFoldLaw2752

/-! See SignLogRetainedExactEnds2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open LowerLeaf (chains rounds slot markAddr slot_lt mark_nat buf_range earlierMark
  AtMark Turn ViaMarks Body Chain Via SmallAcc)
open LeafMark (live endpointAddr)
open PairWrite (Node Ends)
variable {l : Layer} {d k j n : ℕ} {s t u v : MachineState} {h : Hash}
  {F : ℕ → Node → Node} {P : MachineState → Prop} {X Z : Node}
open LowerLeaf (PacketExit Fed pads turn_spec)
open Verifier.Reference.Selected (PlainRun Filled)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.U2752.Signer.Scan
variable {tree : Word} {f : ℕ} {q : ChainDigit.Address}
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
open Verifier
open LowerFold (firstIndex padded)
variable {i : Fin 9} {ys : PairWrite.Ends}
open LowerLeaf (AtChain ResultLeaf difference seedWords chosen digits)
open LowerLeaf.All (Buffer)
variable {m pos coeff : ℕ}

theorem endParts {x y : BitVec 129} (lo : x.extractLsb' 0 64 = y.extractLsb' 0 64)
    (mid : x.extractLsb' 64 64 = y.extractLsb' 64 64)
    (hi : BitVec.ofNat 64 (PairWrite.high x) = BitVec.ofNat 64 (PairWrite.high y)) : x = y := by
  have bit : x.getLsbD 128 = y.getLsbD 128 := by
    unfold PairWrite.high at hi
    cases ex : x.getLsbD 128 <;> cases ey : y.getLsbD 128 <;> try rfl
    all_goals rw [ex,ey] at hi
    all_goals contradiction
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  by_cases a : i < 64
  · have e := congrArg (fun z : BitVec 64 => z.getLsbD i) lo
    simpa only [BitVec.getLsbD_extractLsb',a,Nat.zero_add,decide_true,Bool.true_and] using e
  by_cases b : i < 128
  · have e := congrArg (fun z : BitVec 64 => z.getLsbD (i-64)) mid
    simpa only [BitVec.getLsbD_extractLsb',show i-64 < 64 by omega,
      show 64+(i-64) = i by omega,decide_true,Bool.true_and] using e
  rw [show i = 128 by omega]
  exact bit

theorem EndRead.unique (a : EndRead s d X) (b : EndRead s d Z) : X = Z :=
  endParts (a.low.symm.trans b.low) (a.middle.symm.trans b.middle) (a.high.symm.trans b.high)

theorem earlierOfVia (path : Via l h 0 n d s t) (hd : d < chains l)
    (all : ActiveEnds l t ys) : Earlier s d ys := by
  intro j hj
  have small := (hj.trans hd).trans_le (LowerLeaf.max_chains l)
  have eq (c : Word) (hc : c ∈ ([0,8,16] : List Word)) :
      t.getMem (endpointAddr j + c) = s.getMem (endpointAddr j + c) := by
    obtain ⟨addr,bound⟩ := LowerLeaf.ep_small small hc
    have buf := buf_range l
    apply path.frame
    · unfold LowerLeaf.unaffected LowerLeaf.awayPacket
      omega
    · unfold LowerLeaf.awayEnd
      omega
  have e := eq 0 (by decide)
  rw [BitVec.add_zero] at e
  have a := all j (hj.trans hd)
  exact ⟨e.symm.trans a.low,(eq 8 (by decide)).symm.trans a.middle,
    (eq 16 (by decide)).symm.trans a.high⟩

def SetupAt (l : Layer) (tree : Word) (f d : ℕ) (ys : PairWrite.Ends) (P : MachineState → Prop) : Prop :=
  ∀ a b : MachineState, a.getReg .x4 = HT3.word f → a.getReg .x9 = HT3.word d →
    a.getMem 0x2008 = tree → Earlier a d ys → PacketExit l a b → P b

theorem MarkLaw.via (law : MarkLaw l h d P F) (hd : d < chains l)
    (ready : SetupAt l tree f d ys P) (path : Via l h 0 n m s t) (le : m ≤ d)
    (hn : n ≤ 25) (coeffs : LeafPoly.Coefficients s n coeff)
    (ix : s.getReg .x27 = BitVec.ofNat 64 pos) (hi : pos < 12)
    (first : AtChain l s 0 n m) (leaf : s.getReg .x4 = HT3.word f)
    (idx : s.getMem 0x2008 = tree) (all : ActiveEnds l t ys) :
    SavedRuns l d F t (ys d) := by
  induction path with
  | endAt => omega
  | @next m s u t hm c rest ih =>
    by_cases same : m = d
    · subst m
      have prev := earlierOfVia (Via.next hm c rest) hd all
      obtain ⟨Z,read,marks⟩ := law.chain hd c coeffs ix hi first.digit
        (fun b => ready s b leaf first.digit idx prev) rest
      rw [read.unique (all d hd)] at marks
      exact marks
    · have eq : u.getMem 0x2008 = s.getMem 0x2008 := by
        have buf := buf_range l
        have i08 : (0x2008 : Word).toNat = 8200 := rfl
        exact c.frame' hm _ ⟨.inr (.inr i08),fun _ => .inl (by rw [i08]; omega)⟩
          (by unfold LowerLeaf.awayEnd; rw [i08]; omega)
      apply ih <;> first
        | exact c.coeffs hm hn coeffs
        | exact (c.regs .x27 (by decide)).trans ix
        | exact c.next
        | exact (c.regs .x4 (by decide)).trans leaf
        | exact eq.trans idx
        | exact all
        | omega

#print axioms SetupAt

#print axioms endParts
#print axioms EndRead.unique
#print axioms earlierOfVia
#print axioms MarkLaw.via
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
