import Uniform2754ChainCompactStore3
import Uniform2754ChainCompactStore3Closed2752
import ShrinkProtoLeaf2752

namespace Uniform2754.ChainCompact.Page.Dataset.ClosedB3
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 180000

theorem protos_eq (i : Nat) : protos i = Uniform2754.ChainCompact.Page.Dataset.B3.protos i := by
  unfold protos Uniform2754.ChainCompact.Page.Dataset.B3.protos
  refine ShrinkProto2752.fork i 1088 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
  · refine ShrinkProto2752.fork i 512 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
    · refine ShrinkProto2752.fork i 256 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
      · refine ShrinkProto2752.fork i 128 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 64 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
        · refine ShrinkProto2752.fork i 192 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
      · refine ShrinkProto2752.fork i 384 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 320 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
        · refine ShrinkProto2752.fork i 448 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
    · refine ShrinkProto2752.fork i 768 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
      · refine ShrinkProto2752.fork i 640 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 576 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
        · refine ShrinkProto2752.fork i 704 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
      · refine ShrinkProto2752.fork i 896 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 832 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
        · refine ShrinkProto2752.fork i 960 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.fork i 1024 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
  · refine ShrinkProto2752.fork i 1664 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
    · refine ShrinkProto2752.fork i 1344 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
      · refine ShrinkProto2752.fork i 1216 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 1152 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
        · refine ShrinkProto2752.fork i 1280 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
      · refine ShrinkProto2752.fork i 1472 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 1408 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
        · refine ShrinkProto2752.fork i 1536 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.fork i 1600 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
    · refine ShrinkProto2752.fork i 1920 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
      · refine ShrinkProto2752.fork i 1792 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 1728 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
        · refine ShrinkProto2752.fork i 1856 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
      · refine ShrinkProto2752.fork i 2048 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 1984 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
        · refine ShrinkProto2752.fork i 2112 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.leaf i _ _ _ _ ?_
            decide +kernel
          · refine ShrinkProto2752.fork i 2176 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel

theorem lookup_eq (k slot : Nat) : lookup k slot = Uniform2754.ChainCompact.Page.Dataset.B3.lookup k slot :=
  protos_eq (base k + slot)

theorem read_eq (q u i : Nat) : read q u i = Uniform2754.ChainCompact.Page.Dataset.B3.read q u i := rfl

#print axioms protos_eq
#print axioms lookup_eq
#print axioms read_eq
end Uniform2754.ChainCompact.Page.Dataset.ClosedB3
