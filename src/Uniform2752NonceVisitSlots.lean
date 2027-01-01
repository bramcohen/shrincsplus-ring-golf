import Uniform2752NonceCandidateVisits

/-! Recover the exact owner sector and step at supplier source slots. See NonceCount2752.md. -/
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


open Physical (Slot)
open Installed.Supplier (VariableSlot)
variable {p : P} (o : Owner p) {t : Fin 6}

theorem decodeColumn (s : Slot) (d : Fin 8) (ok : VariableSlot s)
    (owner : s.site / (if s.row = 0 then 2 else 4) = o.val)
    (sector : (if s.row = 0 then s.site % 2 else 2 + s.site % 4) = t.val)
    (step : 7 - s.degree = d.val) :
    Block.decode p s = some ⟨o,t,d⟩ := by
  have small : s.site / (if s.row = 0 then 2 else 4) < (width p).owners := by
    rw [owner]
    exact o.isLt
  unfold Block.decode
  rw [if_pos ok]
  dsimp only
  rw [dif_pos small]
  apply congrArg some
  congr 1
  · exact Fin.ext owner
  · exact Fin.ext sector
  · exact Fin.ext step

def qSlot (h : 2 ≤ t.val) (d : Fin 8) : Slot :=
  ⟨widen (packed p),1,(siteIndex p (qs o t h)).val,7-d.val⟩

def hSlot (h : t.val < 2) (d : Fin 8) : Slot :=
  ⟨widen (packed p),0,(hs o t h).val,7-d.val⟩

theorem decodeQ (h : 2 ≤ t.val) (d : Fin 8) :
    Block.decode p (qSlot o h d) = some ⟨o,t,d⟩ := by
  apply decodeColumn
  · exact ⟨Nat.lt_succ_self 1,(siteIndex p (qs o t h)).isLt,by change 7-d.val < 8; omega,
      fun e => False.elim (Nat.one_ne_zero e)⟩
  · change (4*o.val+(t.val-2))/4 = o.val
    omega
  · change 2 + (4*o.val+(t.val-2))%4 = t.val
    omega
  · change 7-(7-d.val) = d.val
    omega

theorem decodeH (h : t.val < 2) (d : Fin 8) (lt : d.val < 7) :
    Block.decode p (hSlot o h d) = some ⟨o,t,d⟩ := by
  apply decodeColumn
  · have small := (hs o t h).isLt
    unfold VariableSlot hSlot
    dsimp only
    omega
  · change (2*o.val+t.val)/2 = o.val
    omega
  · change (2*o.val+t.val)%2 = t.val
    omega
  · change 7-(7-d.val) = d.val
    omega

#print axioms decodeColumn
#print axioms decodeQ
#print axioms decodeH


end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
