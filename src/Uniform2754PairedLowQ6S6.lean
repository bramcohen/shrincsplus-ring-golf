import Uniform2754PairedLowQ6S3
namespace Alias29.PairLite.Tape.P1.Q6M6
set_option maxHeartbeats 155000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 450000
def base := restart 16 6 8 3 Q6M3.edge 3
def cols := MaskColumns.offers Q6M3.commonMask base
def edge := lookup cols base
theorem checked : test base cols 0 9 = true :=
  MaskColumns.slice_of_fits (mask:=Q6M3.commonMask) (B:=base) (lo:=0) (n:=9) (by decide +kernel) (by decide)
#print axioms checked
end Alias29.PairLite.Tape.P1.Q6M6
