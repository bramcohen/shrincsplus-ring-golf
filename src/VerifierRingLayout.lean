import VerifierRingFront

/-! Identify the metadata and the 47 serialized digits with the current
digest packet. The public 2,755-byte proof can supply the route and
rank projections because they do not depend on the mark radix. Always
take the rectangle coordinates from the 2,752-byte layout. -/
namespace Alias29.U2752.Verifier.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1600000
open Uniform2752.Digest (Accepted)

private def shared (a : Accepted) : Digest.Accepted :=
  ⟨a.val.toFin, a.property.1, a.property.2.1, a.property.2.2.1,
   a.property.2.2.2.trans_le (by decide)⟩

def positions (a : Accepted) := (Uniform2752.Digest.layout a).1.1
def routeOf (a : Accepted) := (Uniform2752.Digest.layout a).1.2.2.2.1
def rankOf (a : Accepted) := (Uniform2752.Digest.layout a).1.2.2.2.2.1

private theorem route_eq (a : Accepted) : route (shared a) = routeOf a := rfl
private theorem rank_eq (a : Accepted) : payloadRank (shared a) = rankOf a := rfl

def metadata (m : Mem) (a : Accepted) : Mem :=
  let p := positions a
  let n := height p.2.1.val p.2.2.2.val
  view m (BitVec.ofNat 64 p.1.val) (BitVec.ofNat 64 p.2.1.val)
    (BitVec.ofNat 64 p.2.2.1.val) (BitVec.ofNat 64 p.2.2.2.val)
    (BitVec.ofNat 64 (routeOf a).2.val)
    (BitVec.ofNat 64 ((routeOf a).1.val%2^n)) (BitVec.ofNat 64 n)

def output (m : Mem) (a : Accepted) := serialize (metadata m a) (Alphabet.decode (rankOf a))

variable {s : MachineState} {a : Accepted}

private theorem words {x : BitVec 256} (d : readBuffer s 4160 32 = x) : Images.Check.Words s x := by
  have h := (Pack.read_iff s 4160 4 x (by decide) (by decide)).mp d
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩

theorem header (loc : Locate.Located a s) (d : readBuffer s 4160 32 = a.val) :
    (st0 4728 s).mem = metadata s.mem a := by
  have raw : (s.getMem 4160 &&& 511).toNat = (positions a).1.val := by
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 9).trans (Locate.firstDigit a.property d)
  have col : (s.getReg .x16).toNat = (positions a).2.1.val := loc.col
  have digit : (s.getReg .x13).toNat = (positions a).2.2.1.val := loc.digit
  have row : (s.getReg .x12).toNat = (positions a).2.2.2.val := loc.row
  have hc := lt_trans (positions a).2.1.isLt (by decide : 992 < 2^64)
  have hr := lt_trans (positions a).2.2.2.isLt (by decide : 412 < 2^64)
  have tail := routeN s a.val (words d) (shared a).property
  have head := headNat s a.val (words d) (shared a).property
    (positions a).2.1.val (positions a).2.2.2.val
  change (routeWord s).toNat = (route (shared a)).2.val at tail
  rw [route_eq] at tail
  rw [metaView, toWord col, toWord digit, toWord row]
  dsimp only
  rw [depth _ _ hc hr, toWord raw, toWord tail, toWord head]
  rfl

theorem expected_eq_output (loc : Locate.Located a s) (d : readBuffer s 4160 32 = a.val) :
    expected s = output s.mem a := by
  unfold expected applyWrites output
  have h := words d
  have g := (shared a).property
  rw [indexFront h g, indexMid h g, header loc d, ←rank_eq]
  exact (serializeEq _ (shared a)).symm

end Alias29.U2752.Verifier.RingDigits
