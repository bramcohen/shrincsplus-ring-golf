import Uniform2754IncompleteSeedBits
import Uniform2754IncompleteTerminalMissed
import Alias29PinAllCdf
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)

open Cover PhysicalRanks Paths EndWord
open _root_.Uniform2754.IncompleteLaw

theorem digit_vec (b : ℕ) (x : Fin (radix b)) (i : Fin 4) :
    entry (unpack (lookup b) x.val) i.val = vec b x i := by
  rw [unpackDigit _ _ _ i.isLt,vec,digitAt,show (4*b+i.val)%4 = i.val by omega]

theorem clear_mask (b : ℕ) (r : Run) (hr : r.valid) (x y : Fin (radix b)) (v : Masks.Mask) :
    clear4 b r x y v ↔
      selects (tableMask r (cmpMask (unpack (lookup b) x.val) (unpack (lookup b) y.val))) v := by
  rw [←runMasks r hr (cmpMask_lt _ _)]
  unfold clear4 selects bits
  apply forall_congr'
  intro i
  have bit (m : ℕ) : (failed r.atSlot m).testBit i.val = fails (r.atSlot i.val) (m.testBit i.val) :=
    encodeBit (fun j => fails (r.atSlot j) (m.testBit j)) i.isLt
  rw [bit,cmpBit _ _ i.isLt,digit_vec,digit_vec,←bidFail,Bool.not_eq_false]

#print axioms clear_mask
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
