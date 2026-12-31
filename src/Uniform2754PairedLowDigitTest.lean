import Uniform2754PairedLowSelect
namespace Alias29.PairLite.Tape.P1
set_option maxHeartbeats 200000000
set_option maxRecDepth 66000
def coherentCheck (C : Columns) : Bool :=
 (List.range 9).all fun x =>
 (List.range 9).all fun y =>
 (List.range 9).all fun z =>
 (List.range 6).all fun k =>
 if retained C k x y z then
  (List.range 3).all fun f => decide (digit (C x y z) f k ≠ 0)
 else true
end Alias29.PairLite.Tape.P1
