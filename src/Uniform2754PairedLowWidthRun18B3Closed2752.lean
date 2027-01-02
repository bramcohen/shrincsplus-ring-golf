import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B4.result
def raw := trimStage Profile28B7.data 18 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "7=?1x&*0D{0?3fkKJl}{8uLN~)<tPQ!e!KhWeUIa@c?y?5jKSSa3jL8E4aqiFmx4h$=!k`)=MR&Aah=`yE^X~Swj;>Apr&kOx&1jgiew>{g+PKte!A1#Yxebn5Tz|HxA$q7%8SR%:448JZ{41ks;>!xR|N@N*1)YL7}HG~elk7o1$zHybFj7#u?Z%~%3pS`aKzZB>aUdAVLdA~qkj!mIO0Mdb&%Uz")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem broadOK : wideTest 18 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
