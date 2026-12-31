import Admission2752
import VerificationFixedHash
import SignLoopTermination
import Keygen2752
import HonestCostTransfer
import SignAverageMoment
import IssuedSignatures
import HT3LoopRefresh2752
import HT3LoopMeta2752
import HT3LoopOrder2752
import TopCall2752
import TopBatchDispatch2752
import KeygenImageChecks
import SignImage2752
import WordMem
import Images2752
import EvaluatedExecuteSplit
import LeafMarkPlain
import SignHT3LegacyCode2752
import HT3FirstEntry2752
import TopTwinsCode
import TopSeekDispatch
import LeafTreeCall
import LeafAllLoop
set_option autoImplicit false
namespace Alias29.U2752.Branch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery mkQuery_blocks)
open Alias29.U2752.LeafMark
open Alias29.U2752.LeafAll (AtChain OutsideLoop loopRegs prepare instr ordinary calls chain_prices
 instructions residual signed)
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
variable {m : Mode} {s t u : MachineState} {f d k n : Nat}
structure Chain0 (m : Mode) (s u : MachineState) (f k d : Nat) (t : MachineState) : Prop where
 pre : AtChain m s f k d
 setupRun : Steps m.image s (22+46*k) (25+67*k) t
 setup : LeafPoly.ChainExit s t (signed m) k
 ready : Ready m t f d 0
 result : Complete m t u f d
 next : AtChain m u f k (d+1)
theorem Chain0.regs {v : MachineState} (q : Chain0 m s u f k d v) : RegsPreserved loopRegs s u :=
 q.setup.regs.trans q.result.regs (by decide) (by decide)
theorem Chain0.frame {v : MachineState} (q : Chain0 m s u f k d v) (p : Word) (hp : Outside m p)
  (n0 : p ≠ endpointAddr d) (n8 : p ≠ endpointAddr d + 8)
  (n16 : p ≠ endpointAddr d + 16) : u.getMem p = s.getMem p := by
 have far := hp.1
 exact (q.result.frame p hp n0 n8 n16).trans
  (q.setup.frame p (by unfold LeafPoly.OutsidePacket; omega))
private theorem end_nat (hd : d < 22) (p : Word) (hp : p.toNat ≤ 16) :
  (endpointAddr d + p).toNat = 0x6000 + 24*d + p.toNat := by
 rw [BitVec.toNat_add, endpoint_nat hd, Nat.mod_eq_of_lt (by omega)]
theorem Chain0.keep {v : MachineState} (q : Chain0 m s u f k d v) (hd : d < 22) (p : Word)
  (hp : Outside m p) (far : p.toNat < 0x6000 + 24*d ∨ 0x6210 ≤ p.toNat) :
  u.getMem p = s.getMem p := by
 have a := endpoint_nat hd
 have b := end_nat hd 8 (by decide)
 have c := end_nat hd 16 (by decide)
 rw [show (8 : Word).toNat = 8 from rfl] at b
 rw [show (16 : Word).toNat = 16 from rfl] at c
 exact q.frame p hp (ne_of_apply_ne BitVec.toNat (by omega))
  (ne_of_apply_ne BitVec.toNat (by omega)) (ne_of_apply_ne BitVec.toNat (by omega))
inductive Via0 (m : Mode) (f k : Nat) : Nat → MachineState → MachineState → Prop
 | endAt (t : MachineState) : Via0 m f k 22 t t
 | next {d : Nat} {s u t v : MachineState} (hd : d < 22) (step : Chain0 m s u f k d v)
    (tail : Via0 m f k (d+1) u t) : Via0 m f k d s t
theorem Via0.keep (path : Via0 m f k d s t) (p : Word) (hp : Outside m p)
  (far : p.toNat < 0x6000 + 24*d ∨ 0x6210 ≤ p.toNat) :
  t.getMem p = s.getMem p := by
 induction path with
 | endAt => rfl
 | next hd q _ ih => exact (ih (by omega)).trans (q.keep hd p hp far)
theorem Via0.frame (path : Via0 m f k d s t) (p : Word) (hp : OutsideLoop m p) :
  t.getMem p = s.getMem p := by
 have far := hp.2
 exact path.keep p hp.1 (by omega)
theorem Via0.regs (path : Via0 m f k d s t) : RegsPreserved loopRegs s t := by
 induction path with
 | endAt => exact .refl _ _
 | next _ q _ ih => exact fun r hr => (ih r hr).trans (q.regs r hr)
end Alias29.U2752.Branch
