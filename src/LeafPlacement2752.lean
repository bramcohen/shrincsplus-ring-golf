import LeafPolyCode2752

/-! The common coefficient loop, Horner prefix and multiply-add body
at five locations. Only the relative JAL words vary within these slices. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 2200000

inductive Site where
  | top (sign : Bool)
  | ht0
  | ht1
  | ht2

namespace Site

def image : Site → Image
  | .top sign => LeafPoly.image sign
  | _ => Signer.image

def coefficient : Site → Word
  | .top sign => LeafPoly.coefficient sign
  | .ht0 => 0x3ebc
  | .ht1 => 0x49d4
  | .ht2 => 0x54d8

def chain : Site → Word
  | .top sign => LeafPoly.chain sign
  | .ht0 => 0x3f10
  | .ht1 => 0x4a28
  | .ht2 => 0x552c

def maddPC : Site → Word
  | .top sign => LeafPoly.maddPC sign
  | .ht0 => 0x4134
  | .ht1 => 0x4c60
  | .ht2 => 0x5750

def coefJump : Site → BitVec 32
  | .top sign => if sign then 0x29000fef else 0x25c00fef
  | .ht1 => 0x27400fef
  | _ => 0x26000fef

def polyJump : Site → BitVec 32
  | .top sign => if sign then 0x20c00fef else 0x1f800fef
  | .ht1 => 0x20400fef
  | _ => 0x1f000fef

def coef (p : Site) := (coefCode false).set 6 p.coefJump
def prefixCode (p : Site) := ((chainCode false).take 15).set 13 p.polyJump

theorem coef_at (p : Site) : CodeAt p.image p.coefficient p.coef := by
  cases p with
  | top sign => exact LeafPoly.coef_at sign
  | _ => exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem chain_at (p : Site) : CodeAt p.image p.chain p.prefixCode := by
  cases p with
  | top sign =>
    have r := CodeAt.sub (LeafPoly.chain_at sign) 0 15 (by cases sign <;> decide)
    rw [BitVec.add_zero] at r
    exact r
  | _ => exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem madd_at (p : Site) : CodeAt p.image p.maddPC maddCode := by
  cases p with
  | top sign => exact LeafPoly.madd_at sign
  | _ => exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

#print axioms coef_at
#print axioms chain_at
#print axioms madd_at

end Site
end Alias29.U2752.LeafPoly

-- rss41002
