import Uniform2754ChainCompactStore9
import Uniform2754ChainCompactStore9Closed2752
import ShrinkProtoLeaf2752

namespace Uniform2754.ChainCompact.Page.Dataset.ClosedB9
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 180000

theorem protos_eq (i : Nat) : protos i = Uniform2754.ChainCompact.Page.Dataset.B9.protos i := by
  unfold protos Uniform2754.ChainCompact.Page.Dataset.B9.protos
  refine ShrinkProto2752.fork i 2048 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
  · refine ShrinkProto2752.fork i 1024 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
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
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
    · refine ShrinkProto2752.fork i 1536 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
      · refine ShrinkProto2752.fork i 1280 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 1152 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 1088 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 1216 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
        · refine ShrinkProto2752.fork i 1408 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 1344 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 1472 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
      · refine ShrinkProto2752.fork i 1792 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 1664 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 1600 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 1728 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
        · refine ShrinkProto2752.fork i 1920 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 1856 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 1984 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
  · refine ShrinkProto2752.fork i 3072 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
    · refine ShrinkProto2752.fork i 2560 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
      · refine ShrinkProto2752.fork i 2304 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 2176 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 2112 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 2240 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
        · refine ShrinkProto2752.fork i 2432 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 2368 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 2496 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
      · refine ShrinkProto2752.fork i 2816 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 2688 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 2624 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 2752 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
        · refine ShrinkProto2752.fork i 2944 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 2880 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 3008 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
    · refine ShrinkProto2752.fork i 3584 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
      · refine ShrinkProto2752.fork i 3328 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 3200 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 3136 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 3264 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
        · refine ShrinkProto2752.fork i 3456 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 3392 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 3520 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
      · refine ShrinkProto2752.fork i 3840 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
        · refine ShrinkProto2752.fork i 3712 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 3648 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 3776 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
        · refine ShrinkProto2752.fork i 3968 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
          · refine ShrinkProto2752.fork i 3904 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
          · refine ShrinkProto2752.fork i 4032 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
            · refine ShrinkProto2752.leaf i _ _ _ _ ?_
              decide +kernel
            · refine ShrinkProto2752.fork i 4096 (fun z => fieldAt 1029 z (i%64)) ?_ ?_
              · refine ShrinkProto2752.leaf i _ _ _ _ ?_
                decide +kernel
              · refine ShrinkProto2752.leaf i _ _ _ _ ?_
                decide +kernel

theorem lookup_eq (k slot : Nat) : lookup k slot = Uniform2754.ChainCompact.Page.Dataset.B9.lookup k slot :=
  protos_eq (base k + slot)

theorem read_eq (q u i : Nat) : read q u i = Uniform2754.ChainCompact.Page.Dataset.B9.read q u i := rfl

#print axioms protos_eq
#print axioms lookup_eq
#print axioms read_eq
end Uniform2754.ChainCompact.Page.Dataset.ClosedB9
