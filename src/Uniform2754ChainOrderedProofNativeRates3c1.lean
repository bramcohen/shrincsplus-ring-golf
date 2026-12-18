import Uniform2754ChainOrderedProofNativeRateBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Rates3c1
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def slot0 := build 1 0 false 0 0 [] [] (by decide +kernel)
def slot1 := build 1 0 false 1 0 [0x215aa8400] [] (by decide +kernel)
def slot2 := build 1 0 false 2 0 [0x5b767cb1e4000,0x2895070344000] [0x1ce3715bd8000,0xf778b43c8000] (by decide +kernel)
def slot3 := build 1 0 false 3 0 [0xcf96d604928940000,0xaa9f635875b0a0000,0x2592b97be605f0000] [0x4fc98983dd7400000,0x5df98270f301c0000,0x1bea9b520bc040000] (by decide +kernel)
def slot4 := build 1 0 true 0 0 [] [] (by decide +kernel)
def slot5 := build 1 0 true 1 0 [] [] (by decide +kernel)
def slot6 := build 1 0 true 2 0 [] [0x20fac39c48000] (by decide +kernel)
def slot7 := build 1 0 true 3 0 [] [0x1131e14c1d03600000,0x477723ae75cc00000] (by decide +kernel)
def slot8 := build 1 1 false 0 0 [0x7d242200,0x12ba0600] [] (by decide +kernel)
def slot9 := build 1 1 false 1 0 [0xef4a1f8da000,0x7a905ef76000,0xc45aec19800] [] (by decide +kernel)
def slot10 := build 1 1 false 2 0 [0x1d4575ba027820000,0x193392fc6a0730000,0x6c4bcc86d64c8000,0x8199ccf97814000] [0,0x91a4142c8360000,0x41dd64efe060000] (by decide +kernel)
def slot11 := build 1 1 true 0 0 [] [] (by decide +kernel)
def slot12 := build 1 1 true 1 0 [] [] (by decide +kernel)
def slot13 := build 1 1 true 2 0 [] [0xf4b1393652100000,0x393f77cdd6980000,0x2faecd79e9f0000] (by decide +kernel)
def slot14 := build 1 2 false 0 0 [0x1eef16879000,0xd6be6181000,0x1cf3bac6000] [] (by decide +kernel)
def slot15 := build 1 2 false 1 0 [0x3b268a9cba350000,0x2ef86e88fa668000,0xcff2d558c9bc000,0x13812ec2e016000] [] (by decide +kernel)
def slot16 := build 1 2 true 0 0 [] [] (by decide +kernel)
def slot17 := build 1 2 true 1 0 [] [] (by decide +kernel)
def slot18 := build 1 3 false 0 0 [0x7a589c9b2908000,0x4f9fdf4f40ec000,0x195c2d7b6702000,0x2c46f2aa068000] [] (by decide +kernel)
def slot19 := build 1 3 true 0 0 [] [] (by decide +kernel)
def rows : Rows 1 := fun k i e l =>
  match k,i,e,l with
  | 0,false,0,0 => some slot0
  | 0,false,1,0 => some slot1
  | 0,false,2,0 => some slot2
  | 0,false,3,0 => some slot3
  | 0,true,0,0 => some slot4
  | 0,true,1,0 => some slot5
  | 0,true,2,0 => some slot6
  | 0,true,3,0 => some slot7
  | 1,false,0,0 => some slot8
  | 1,false,1,0 => some slot9
  | 1,false,2,0 => some slot10
  | 1,true,0,0 => some slot11
  | 1,true,1,0 => some slot12
  | 1,true,2,0 => some slot13
  | 2,false,0,0 => some slot14
  | 2,false,1,0 => some slot15
  | 2,true,0,0 => some slot16
  | 2,true,1,0 => some slot17
  | 3,false,0,0 => some slot18
  | 3,true,0,0 => some slot19
  | _,_,_,_ => none
#print axioms rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Rates3c1
