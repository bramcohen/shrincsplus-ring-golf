import Uniform2754ChainOrderedProofNativeRateBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Rates3c2
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def slot0 := build 2 0 false 0 0 [] [] (by decide +kernel)
def slot1 := build 2 0 false 0 1 [] [] (by decide +kernel)
def slot2 := build 2 0 false 0 2 [] [] (by decide +kernel)
def slot3 := build 2 0 false 0 3 [] [] (by decide +kernel)
def slot4 := build 2 0 false 1 0 [] [] (by decide +kernel)
def slot5 := build 2 0 false 1 1 [] [] (by decide +kernel)
def slot6 := build 2 0 false 1 2 [] [0x1f5b8758906780000,0x104df954f35880000] (by decide +kernel)
def slot7 := build 2 0 false 2 0 [0x55049f070c000,0x28728bc64000] [0x20fabbb348000] (by decide +kernel)
def slot8 := build 2 0 false 2 1 [0x28db9de80f4080000,0x2bb4774c45efc0000,0x13ff213a33040000] [0xf0e102a7d4900000,0x104df56bd24880000] (by decide +kernel)
def slot9 := build 2 0 false 3 0 [0x1fa17e714bbbed0000,0x36ee67e0e019b0000,0x1a3161b456dc8000] [0x140fec1f5226d00000,0x2155775b11e100000,0x8f8f7f2123e0000] (by decide +kernel)
def slot10 := build 2 0 true 0 0 [] [] (by decide +kernel)
def slot11 := build 2 0 true 0 1 [] [] (by decide +kernel)
def slot12 := build 2 0 true 0 2 [] [] (by decide +kernel)
def slot13 := build 2 0 true 0 3 [] [] (by decide +kernel)
def slot14 := build 2 0 true 1 0 [] [] (by decide +kernel)
def slot15 := build 2 0 true 1 1 [] [] (by decide +kernel)
def slot16 := build 2 0 true 1 2 [] [] (by decide +kernel)
def slot17 := build 2 0 true 2 0 [] [] (by decide +kernel)
def slot18 := build 2 0 true 2 1 [] [] (by decide +kernel)
def slot19 := build 2 0 true 3 0 [] [0x968d409c30a100000,0x77fac75d32180000] (by decide +kernel)
def slot20 := build 2 1 false 0 0 [0x236c4800,0x5ba3a00] [] (by decide +kernel)
def slot21 := build 2 1 false 0 1 [0x11060c93c000,0x15558d35f000,0x2d4e14ca000] [] (by decide +kernel)
def slot22 := build 2 1 false 0 2 [0xb352fa94e480000,0x13a6bbe3342a0000,0xc6fc7b4b4260000,0x1665ea271da0000] [0x724451ac201c0000,0x412bbcc7f2d00000,0x1cb28324bf60000] (by decide +kernel)
def slot23 := build 2 1 false 1 0 [0x12bd986eb0000,0x24c6a5a90000,0x19080d62800] [] (by decide +kernel)
def slot24 := build 2 1 false 1 1 [0x89127fcd258a0000,0xac4b9f4683720000,0x1354e4dad421c000,0xc600b1e0268000] [] (by decide +kernel)
def slot25 := build 2 1 false 2 0 [0x5257d0cef4b088000,0xda992db5f7a14000,0x10b740512d4b2000,0x7598d1089c7000] [0x3515204122c80000,0xa15a88440640000,0x8cfdf350dd8000] (by decide +kernel)
def slot26 := build 2 1 true 0 0 [] [] (by decide +kernel)
def slot27 := build 2 1 true 0 1 [] [] (by decide +kernel)
def slot28 := build 2 1 true 0 2 [] [] (by decide +kernel)
def slot29 := build 2 1 true 1 0 [] [] (by decide +kernel)
def slot30 := build 2 1 true 1 1 [] [] (by decide +kernel)
def slot31 := build 2 1 true 2 0 [] [0x836a0bfb86fc0000,0x17606551dcb80000,0x9a2b5963758000] (by decide +kernel)
def slot32 := build 2 2 false 0 0 [0x2487bb42b000,0x760d0fc1400,0x5fdd8cfe00] [] (by decide +kernel)
def slot33 := build 2 2 false 0 1 [0xfe12a93b7250000,0x16ceff98f8d48000,0x3eb78fde80fe000,0x2f64f80452e000] [] (by decide +kernel)
def slot34 := build 2 2 false 1 0 [0x9f4c469c567a4000,0x21a6957aa813c000,0x334f0e7ff642000,0x1aca9e2528b800] [] (by decide +kernel)
def slot35 := build 2 2 true 0 0 [] [] (by decide +kernel)
def slot36 := build 2 2 true 0 1 [] [] (by decide +kernel)
def slot37 := build 2 2 true 1 0 [] [] (by decide +kernel)
def slot38 := build 2 3 false 0 0 [0x11f898b77f0b8000,0x4c0f8e6193be800,0x83a7624611fc00,0x505cc857d1400] [] (by decide +kernel)
def slot39 := build 2 3 true 0 0 [] [] (by decide +kernel)
def rows : Rows 2 := fun k i e l =>
  match k,i,e,l with
  | 0,false,0,0 => some slot0
  | 0,false,0,1 => some slot1
  | 0,false,0,2 => some slot2
  | 0,false,0,3 => some slot3
  | 0,false,1,0 => some slot4
  | 0,false,1,1 => some slot5
  | 0,false,1,2 => some slot6
  | 0,false,2,0 => some slot7
  | 0,false,2,1 => some slot8
  | 0,false,3,0 => some slot9
  | 0,true,0,0 => some slot10
  | 0,true,0,1 => some slot11
  | 0,true,0,2 => some slot12
  | 0,true,0,3 => some slot13
  | 0,true,1,0 => some slot14
  | 0,true,1,1 => some slot15
  | 0,true,1,2 => some slot16
  | 0,true,2,0 => some slot17
  | 0,true,2,1 => some slot18
  | 0,true,3,0 => some slot19
  | 1,false,0,0 => some slot20
  | 1,false,0,1 => some slot21
  | 1,false,0,2 => some slot22
  | 1,false,1,0 => some slot23
  | 1,false,1,1 => some slot24
  | 1,false,2,0 => some slot25
  | 1,true,0,0 => some slot26
  | 1,true,0,1 => some slot27
  | 1,true,0,2 => some slot28
  | 1,true,1,0 => some slot29
  | 1,true,1,1 => some slot30
  | 1,true,2,0 => some slot31
  | 2,false,0,0 => some slot32
  | 2,false,0,1 => some slot33
  | 2,false,1,0 => some slot34
  | 2,true,0,0 => some slot35
  | 2,true,0,1 => some slot36
  | 2,true,1,0 => some slot37
  | 3,false,0,0 => some slot38
  | 3,true,0,0 => some slot39
  | _,_,_,_ => none
#print axioms rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Rates3c2
