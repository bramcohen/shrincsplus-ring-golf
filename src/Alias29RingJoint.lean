import Alias29RingSupport
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200

open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open Digest Loop Retry FieldTree.Sr
noncomputable section
variable {s n k i x t q P} {seed : BitVec 128} {v u : MachineState} {y c z d}


abbrev ResultPair := Option ((VT × VT) × BitVec 256)
def joint (x : Accepted) (y : List Nat × Node) (z : Plan.Output) :=
  fullUP (upCtx (ftsCtx (Pre.position x) (tops (height x) z)) (height x) 0 (Pre.position x/512) (Pre.first x))
    (accU (skipOK 0) 0 (y.2.toNat % Pre.htCarryT 0)) (ftsShape (height x)) (height x)

def frameSearch (u : MachineState) (h : Nat) := uMem ++
  [(heap h+64,heap h + 64*tip0 h),(MS_STATE,MS_TAB_END),stk u 192]
structure Found (x : Accepted) (y : List Nat × Node) (u w : MachineState) (r : ResultPair) (c : ExecCost) : Prop where
  ret : Dp.Ret u w Startup.callerClob (frameSearch u (height x))
  cost : Cost c 141297741 819689
  result : match r with
    | none => w.getReg .x10 = 0#64
    | some (p,a) => w.getReg .x10 = 1#64 ∧ PairAt w (BitVec.ofNat 64 (heap (height x))) (ftsShape (height x)) p ∧
      Sr.WDigs w ((decodeHWotsTarget 0 (y.2.toNat % Pre.htCarryT 0) a).getD []) (htL 0)

theorem limitsSearch {h : Nat} (l : Height h) :
    msCyc h + PC * mTop 4 ≤ 141297741 ∧ mTop 4 + (ftsShape h).hard ≤ 819689 ∧
    heap h < 2^64 ∧ heap h % 32 = 0 ∧ 0x5000 ≤ heap h ∧ heap h + 128 * tip0 h ≤ MS_STATE := by
  obtain ⟨a,b⟩ := l
  interval_cases h <;> decide +kernel

theorem searchWith (driver : MsUFSpec) (h : Start P q s n k i x t) (g : ∀ u, P u → Pre.Inputs seed u)
    (a0 : ∀ u, P u → dp u 0)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c)
    (e : Entered (entryConditions h g p) u z d) :
    SimRun Sign.image u (joint x y z) 142117430 (Found x y u) := by
  have a := support h g a0 p e
  obtain ⟨l,j⟩ := fit x
  obtain ⟨ta,tb,hh,h32,hlo,hhi⟩ := limitsSearch (fit x)
  obtain ⟨pos,lf⟩ := Pre.valid x
  have w : (BitVec.ofNat 64 (heap (height x))).toNat = heap (height x) := bv_ofNat_toNat_of_lt hh
  have m : (BitVec.ofNat 64 (table (height x))).toNat = Pre.RO_MS + 640 * height x := by
    unfold table Pre.RO_MS;rw [bv_ofNat_toNat_of_lt (by omega)]
  have r := driver u (Pre.position x) (Pre.position x/512) (Pre.first x) (y.2.toNat % Pre.htCarryT 0) (height x)
    (tops (height x) z) _ _ _ e.call.pcOk l j pos (by omega) lf (Nat.mod_lt _ (by decide)) a.ready a.first a.tab
    (by rw [m];unfold Pre.RO_MS;omega) (by rw [m];have := a.high;omega)
    (by rw [m];unfold Pre.RO_MS MEMORY_BYTES;omega) (by rw [w];exact h32)
    (by rw [w];exact hlo) (by rw [w];exact hhi) (e.heapData _) a.sp e.call.tab e.call.dst a.arg
  refine r.conseq (by omega) ?_
  rintro w' r c ⟨ret,cost,out⟩ _
  rw [w] at ret
  exact ⟨ret,⟨cost.1.trans (Nat.add_le_add_left ta _),cost.2.1.trans tb,cost.2.2⟩,out⟩
#print axioms searchWith
end
end Alias29.Images.Ring
