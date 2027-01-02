import Uniform2752NonceSeedPort
import Uniform2752NonceDeepTop
import Uniform2752NonceStoredOperands

/-! Identify the seed triple and the actual degree 35 reply at each port. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.U2752.Verifier (Unary Forward)
open _root_.Alias29.U2752.Signer.Scan.RingRows (w)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (initial pairQuery parentAt closeAt)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (nodeOf menuPair menuUnary)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Position)
open Bottom (Row Site Degree)

open _root_.Alias29.U2752.Signer.Scan (RingRows Stores)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin
  (SeedPort seedPacket keyRegs readSeedValue seedRegs)
open _root_.Alias29.U2752.SignerLog (sub layout_ok size_lt_limit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid Front Launch Retained RowRead)
open _root_.Alias29.U2752.Verifier (Unpack)
open Installed (U seedCell sampled)
variable {x : Paid} {d w₀ z s t u a b v m : MachineState} {y k : ℕ}

def keyLab (sk : SecretKey) : Lab := ⟨sk.toNat / 2^128,by have := sk.isLt; omega⟩

theorem portKey (f : Front x d w₀ y u z a b) (meta : Stores.RingMeta.Ordinary z m)
    (port : SeedPort m v k 45) : keyRegs v = limbs (keyLab x.sk) := by
  have init := _root_.Alias29.Images.StartupGuard.initial_inputs sub x.sk x.m rfl rfl
    layout_ok size_lt_limit
  have low : v.getMem 16 = x.sk.extractLsb' 128 64 :=
    (port.frame 16 (by decide)).trans ((meta.outside 16 (by decide) (by decide)
      (.inl (by decide))).trans ((f.ring.extra 16 (.inl (.inr (.inl (.inl rfl))))).trans
      ((x.scan.carry.seed 16 (.inl rfl)).trans (init.key 2 (by decide)))))
  have high : v.getMem 24 = x.sk.extractLsb' 192 64 :=
    (port.frame 24 (by decide)).trans ((meta.outside 24 (by decide) (by decide)
      (.inl (by decide))).trans ((f.ring.extra 24 (.inl (.inr (.inl (.inr rfl))))).trans
      ((x.scan.carry.seed 24 (.inr rfl)).trans (init.key 3 (by decide)))))
  rw [keyRegs,low,high,limbs,keyLab]
  have := x.sk.isLt
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
      show (0 : Limb).toNat = 0 from rfl] <;> omega

theorem portRead (h : Hash) (sk : SecretKey) (p : Position) (hd : Limb)
    (head : hd.toNat = 231+p.val*2^8) (i : Site)
    (port : SeedPort m v i.val 45) (hdr : m.getMem 4096 = hd) (pad : m.getMem 4112 = 0)
    (key : keyRegs v = limbs (keyLab sk)) :
    seedRegs h v = limbs (Bottom.firstWord (sampled sk h (p,Bottom.row45,i,35)).toFin) := by
  have call : RingRows.Port (RingRows.seed.res.toState v) :=
    ⟨port.port.mode,port.port.input,port.port.len,port.port.output⟩
  have q := seedPacket port.port ((port.frame 4112 (by decide)).trans pad)
  rw [port.frame 4096 (by decide),hdr,port.base,key] at q
  have eq : Unary.query hd (Unary.tag (w (initial i.val 45)) 35) (limbs (keyLab sk)) =
      deepQuery (seedCell sk (p,Bottom.row45,i,35)) :=
    unaryAt head Bottom.row45 i 35 (keyLab sk)
  rw [seedRegs,readSeedValue call,q,eq,decodeSeed]
  <;> rfl

#print axioms portKey
#print axioms portRead

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
