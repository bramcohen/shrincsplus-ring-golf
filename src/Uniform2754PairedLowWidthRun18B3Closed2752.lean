import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 18 8 3 WidthRun18B4.result
def mask : Nat := (eval% MaskColumns.widthMask "7=?1x&*0D{0?3fkKJl}{8uLN~)<tPQ!e!KhWeUIa@c?y?5jKSSa3jL8E4aqiFmx4h$=!k`)=MR&Aah=`yE^X~Swj;>Apr&kOx&1jgiew>{g+PKte!A1#Yxebn5Tz|HxA$q7%8SR%:448JZ{41ks;>!xR|N@N*1)YL7}HG~elk7o1$zHybFj7#u?Z%~%3pS`aKzZB>aUdAVLdA~qkj!mIO0Mdb&%Uz")
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
