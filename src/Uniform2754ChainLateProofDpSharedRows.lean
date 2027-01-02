import Uniform2754ChainLateProofDpSharedCharge
import Uniform2754ChainLateProofDpSharedCheck32K0
import Uniform2754ChainLateProofDpSharedCheck32K1
import Uniform2754ChainLateProofDpSharedCheck32K2
import Uniform2754ChainLateProofDpSharedCheck33K0
import Uniform2754ChainLateProofDpSharedCheck33K1
import Uniform2754ChainLateProofDpSharedCheck33K2
import Uniform2754ChainLateProofDpSharedCheck34K0
import Uniform2754ChainLateProofDpSharedCheck34K1
import Uniform2754ChainLateProofDpSharedCheck34K2
import Uniform2754ChainLateProofDpSharedCheck35K0
import Uniform2754ChainLateProofDpSharedCheck35K1
import Uniform2754ChainLateProofDpSharedCheck35K2
import Uniform2754ChainLateProofDpSharedCheck36K0
import Uniform2754ChainLateProofDpSharedCheck36K1
import Uniform2754ChainLateProofDpSharedCheck36K2
import Uniform2754ChainLateProofDpSharedCheck37K0
import Uniform2754ChainLateProofDpSharedCheck37K1
import Uniform2754ChainLateProofDpSharedCheck37K2
import Uniform2754ChainLateProofDpSharedCheck38K0
import Uniform2754ChainLateProofDpSharedCheck38K1
import Uniform2754ChainLateProofDpSharedCheck38K2
import Uniform2754ChainLateProofDpSharedCheck39K0
import Uniform2754ChainLateProofDpSharedCheck39K1
import Uniform2754ChainLateProofDpSharedCheck39K2
import Uniform2754ChainLateProofDpSharedTotal
import Uniform2754LateWeightedShareR32K0N17
import Uniform2754LateWeightedShareR32K0N19
import Uniform2754LateWeightedShareR32K0N21
import Uniform2754LateWeightedShareR32K0N22
import Uniform2754LateWeightedShareR32K0N23
import Uniform2754LateWeightedShareR32K0N24
import Uniform2754LateWeightedShareR32K0N26
import Uniform2754LateWeightedShareR32K0N28
import Uniform2754LateWeightedShareR32K1N19
import Uniform2754LateWeightedShareR32K1N22
import Uniform2754LateWeightedShareR32K1N24
import Uniform2754LateWeightedShareR32K1N26
import Uniform2754LateWeightedShareR32K1N28
import Uniform2754LateWeightedShareR32K2N28
import Uniform2754LateWeightedShareR33K0N18
import Uniform2754LateWeightedShareR33K0N20
import Uniform2754LateWeightedShareR33K0N22
import Uniform2754LateWeightedShareR33K0N24
import Uniform2754LateWeightedShareR33K0N26
import Uniform2754LateWeightedShareR33K0N28
import Uniform2754LateWeightedShareR33K1N21
import Uniform2754LateWeightedShareR33K1N25
import Uniform2754LateWeightedShareR33K1N28
import Uniform2754LateWeightedShareR33K2N28
import Uniform2754LateWeightedShareR34K0N20
import Uniform2754LateWeightedShareR34K0N24
import Uniform2754LateWeightedShareR34K0N28
import Uniform2754LateWeightedShareR34K1N23
import Uniform2754LateWeightedShareR34K1N28
import Uniform2754LateWeightedShareR34K2N28
import Uniform2754LateWeightedShareR35K0N19
import Uniform2754LateWeightedShareR35K0N22
import Uniform2754LateWeightedShareR35K0N25
import Uniform2754LateWeightedShareR35K0N28
import Uniform2754LateWeightedShareR35K1N20
import Uniform2754LateWeightedShareR35K1N24
import Uniform2754LateWeightedShareR35K1N28
import Uniform2754LateWeightedShareR35K2N28
import Uniform2754LateWeightedShareR36K0N28
import Uniform2754LateWeightedShareR36K1N28
import Uniform2754LateWeightedShareR36K2N28
import Uniform2754LateWeightedShareR37K0N28
import Uniform2754LateWeightedShareR37K1N28
import Uniform2754LateWeightedShareR37K2N28
import Uniform2754LateWeightedShareR38K0N28
import Uniform2754LateWeightedShareR38K1N28
import Uniform2754LateWeightedShareR38K2N28
import Uniform2754LateWeightedShareR39K0N28
import Uniform2754LateWeightedShareR39K1N28
import Uniform2754LateWeightedShareR39K2N28

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Fast
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

private abbrev mkC {j : Fin 44} {k : Fin 3} {i : Fin 28} {u h z top bot cap ticks : ℕ}
    (ck : packedReceipt j k i u h z top bot cap ticks = true)
    (row : Shared (Factors.ofNum u h z) ⟨Event.width k, i.val + 1, j.val⟩ cap)
    (lo : 12 ≤ j.val := by decide) (hu : 4096 ≤ u := by decide)
    (hh : 4096 ≤ h := by decide) (hz : 4096 ≤ z := by decide) :
    Option SharedCharge :=
  some ⟨j, k, i, ticks, sharedCharge lo hu hh hz ck row⟩

def sharedRows : SharedCharges := fun j k i =>
  match j.val, k.val, i.val with
  | 32, 0, 9 => mkC priceR32K0N10 ShareR32K0N17.bound10
  | 32, 0, 10 => mkC priceR32K0N11 ShareR32K0N17.bound11
  | 32, 0, 11 => mkC priceR32K0N12 ShareR32K0N17.bound12
  | 32, 0, 12 => mkC priceR32K0N13 ShareR32K0N17.bound13
  | 32, 0, 13 => mkC priceR32K0N14 ShareR32K0N17.bound14
  | 32, 0, 14 => mkC priceR32K0N15 ShareR32K0N17.bound15
  | 32, 0, 15 => mkC priceR32K0N16 ShareR32K0N17.bound16
  | 32, 0, 16 => mkC priceR32K0N17 ShareR32K0N17.bound17
  | 32, 0, 17 => mkC priceR32K0N18 ShareR32K0N19.bound18
  | 32, 0, 18 => mkC priceR32K0N19 ShareR32K0N19.bound19
  | 32, 0, 19 => mkC priceR32K0N20 ShareR32K0N21.bound20
  | 32, 0, 20 => mkC priceR32K0N21 ShareR32K0N21.bound21
  | 32, 0, 21 => mkC priceR32K0N22 ShareR32K0N22.bound22
  | 32, 0, 22 => mkC priceR32K0N23 ShareR32K0N23.bound23
  | 32, 0, 23 => mkC priceR32K0N24 ShareR32K0N24.bound24
  | 32, 0, 24 => mkC priceR32K0N25 ShareR32K0N26.bound25
  | 32, 0, 25 => mkC priceR32K0N26 ShareR32K0N26.bound26
  | 32, 0, 26 => mkC priceR32K0N27 ShareR32K0N28.bound27
  | 32, 0, 27 => mkC priceR32K0N28 ShareR32K0N28.bound28
  | 32, 1, 9 => mkC priceR32K1N10 ShareR32K1N19.bound10
  | 32, 1, 10 => mkC priceR32K1N11 ShareR32K1N19.bound11
  | 32, 1, 11 => mkC priceR32K1N12 ShareR32K1N19.bound12
  | 32, 1, 12 => mkC priceR32K1N13 ShareR32K1N19.bound13
  | 32, 1, 13 => mkC priceR32K1N14 ShareR32K1N19.bound14
  | 32, 1, 14 => mkC priceR32K1N15 ShareR32K1N19.bound15
  | 32, 1, 15 => mkC priceR32K1N16 ShareR32K1N19.bound16
  | 32, 1, 16 => mkC priceR32K1N17 ShareR32K1N19.bound17
  | 32, 1, 17 => mkC priceR32K1N18 ShareR32K1N19.bound18
  | 32, 1, 18 => mkC priceR32K1N19 ShareR32K1N19.bound19
  | 32, 1, 19 => mkC priceR32K1N20 ShareR32K1N22.bound20
  | 32, 1, 20 => mkC priceR32K1N21 ShareR32K1N22.bound21
  | 32, 1, 21 => mkC priceR32K1N22 ShareR32K1N22.bound22
  | 32, 1, 22 => mkC priceR32K1N23 ShareR32K1N24.bound23
  | 32, 1, 23 => mkC priceR32K1N24 ShareR32K1N24.bound24
  | 32, 1, 24 => mkC priceR32K1N25 ShareR32K1N26.bound25
  | 32, 1, 25 => mkC priceR32K1N26 ShareR32K1N26.bound26
  | 32, 1, 26 => mkC priceR32K1N27 ShareR32K1N28.bound27
  | 32, 1, 27 => mkC priceR32K1N28 ShareR32K1N28.bound28
  | 32, 2, 9 => mkC priceR32K2N10 ShareR32K2N28.bound10
  | 32, 2, 10 => mkC priceR32K2N11 ShareR32K2N28.bound11
  | 32, 2, 11 => mkC priceR32K2N12 ShareR32K2N28.bound12
  | 32, 2, 12 => mkC priceR32K2N13 ShareR32K2N28.bound13
  | 32, 2, 13 => mkC priceR32K2N14 ShareR32K2N28.bound14
  | 32, 2, 14 => mkC priceR32K2N15 ShareR32K2N28.bound15
  | 32, 2, 15 => mkC priceR32K2N16 ShareR32K2N28.bound16
  | 32, 2, 16 => mkC priceR32K2N17 ShareR32K2N28.bound17
  | 32, 2, 17 => mkC priceR32K2N18 ShareR32K2N28.bound18
  | 32, 2, 18 => mkC priceR32K2N19 ShareR32K2N28.bound19
  | 32, 2, 19 => mkC priceR32K2N20 ShareR32K2N28.bound20
  | 32, 2, 20 => mkC priceR32K2N21 ShareR32K2N28.bound21
  | 32, 2, 21 => mkC priceR32K2N22 ShareR32K2N28.bound22
  | 32, 2, 22 => mkC priceR32K2N23 ShareR32K2N28.bound23
  | 32, 2, 23 => mkC priceR32K2N24 ShareR32K2N28.bound24
  | 32, 2, 24 => mkC priceR32K2N25 ShareR32K2N28.bound25
  | 32, 2, 25 => mkC priceR32K2N26 ShareR32K2N28.bound26
  | 32, 2, 26 => mkC priceR32K2N27 ShareR32K2N28.bound27
  | 32, 2, 27 => mkC priceR32K2N28 ShareR32K2N28.bound28
  | 33, 0, 9 => mkC priceR33K0N10 ShareR33K0N18.bound10
  | 33, 0, 10 => mkC priceR33K0N11 ShareR33K0N18.bound11
  | 33, 0, 11 => mkC priceR33K0N12 ShareR33K0N18.bound12
  | 33, 0, 12 => mkC priceR33K0N13 ShareR33K0N18.bound13
  | 33, 0, 13 => mkC priceR33K0N14 ShareR33K0N18.bound14
  | 33, 0, 14 => mkC priceR33K0N15 ShareR33K0N18.bound15
  | 33, 0, 15 => mkC priceR33K0N16 ShareR33K0N18.bound16
  | 33, 0, 16 => mkC priceR33K0N17 ShareR33K0N18.bound17
  | 33, 0, 17 => mkC priceR33K0N18 ShareR33K0N18.bound18
  | 33, 0, 18 => mkC priceR33K0N19 ShareR33K0N20.bound19
  | 33, 0, 19 => mkC priceR33K0N20 ShareR33K0N20.bound20
  | 33, 0, 20 => mkC priceR33K0N21 ShareR33K0N22.bound21
  | 33, 0, 21 => mkC priceR33K0N22 ShareR33K0N22.bound22
  | 33, 0, 22 => mkC priceR33K0N23 ShareR33K0N24.bound23
  | 33, 0, 23 => mkC priceR33K0N24 ShareR33K0N24.bound24
  | 33, 0, 24 => mkC priceR33K0N25 ShareR33K0N26.bound25
  | 33, 0, 25 => mkC priceR33K0N26 ShareR33K0N26.bound26
  | 33, 0, 26 => mkC priceR33K0N27 ShareR33K0N28.bound27
  | 33, 0, 27 => mkC priceR33K0N28 ShareR33K0N28.bound28
  | 33, 1, 9 => mkC priceR33K1N10 ShareR33K1N21.bound10
  | 33, 1, 10 => mkC priceR33K1N11 ShareR33K1N21.bound11
  | 33, 1, 11 => mkC priceR33K1N12 ShareR33K1N21.bound12
  | 33, 1, 12 => mkC priceR33K1N13 ShareR33K1N21.bound13
  | 33, 1, 13 => mkC priceR33K1N14 ShareR33K1N21.bound14
  | 33, 1, 14 => mkC priceR33K1N15 ShareR33K1N21.bound15
  | 33, 1, 15 => mkC priceR33K1N16 ShareR33K1N21.bound16
  | 33, 1, 16 => mkC priceR33K1N17 ShareR33K1N21.bound17
  | 33, 1, 17 => mkC priceR33K1N18 ShareR33K1N21.bound18
  | 33, 1, 18 => mkC priceR33K1N19 ShareR33K1N21.bound19
  | 33, 1, 19 => mkC priceR33K1N20 ShareR33K1N21.bound20
  | 33, 1, 20 => mkC priceR33K1N21 ShareR33K1N21.bound21
  | 33, 1, 21 => mkC priceR33K1N22 ShareR33K1N25.bound22
  | 33, 1, 22 => mkC priceR33K1N23 ShareR33K1N25.bound23
  | 33, 1, 23 => mkC priceR33K1N24 ShareR33K1N25.bound24
  | 33, 1, 24 => mkC priceR33K1N25 ShareR33K1N25.bound25
  | 33, 1, 25 => mkC priceR33K1N26 ShareR33K1N28.bound26
  | 33, 1, 26 => mkC priceR33K1N27 ShareR33K1N28.bound27
  | 33, 1, 27 => mkC priceR33K1N28 ShareR33K1N28.bound28
  | 33, 2, 9 => mkC priceR33K2N10 ShareR33K2N28.bound10
  | 33, 2, 10 => mkC priceR33K2N11 ShareR33K2N28.bound11
  | 33, 2, 11 => mkC priceR33K2N12 ShareR33K2N28.bound12
  | 33, 2, 12 => mkC priceR33K2N13 ShareR33K2N28.bound13
  | 33, 2, 13 => mkC priceR33K2N14 ShareR33K2N28.bound14
  | 33, 2, 14 => mkC priceR33K2N15 ShareR33K2N28.bound15
  | 33, 2, 15 => mkC priceR33K2N16 ShareR33K2N28.bound16
  | 33, 2, 16 => mkC priceR33K2N17 ShareR33K2N28.bound17
  | 33, 2, 17 => mkC priceR33K2N18 ShareR33K2N28.bound18
  | 33, 2, 18 => mkC priceR33K2N19 ShareR33K2N28.bound19
  | 33, 2, 19 => mkC priceR33K2N20 ShareR33K2N28.bound20
  | 33, 2, 20 => mkC priceR33K2N21 ShareR33K2N28.bound21
  | 33, 2, 21 => mkC priceR33K2N22 ShareR33K2N28.bound22
  | 33, 2, 22 => mkC priceR33K2N23 ShareR33K2N28.bound23
  | 33, 2, 23 => mkC priceR33K2N24 ShareR33K2N28.bound24
  | 33, 2, 24 => mkC priceR33K2N25 ShareR33K2N28.bound25
  | 33, 2, 25 => mkC priceR33K2N26 ShareR33K2N28.bound26
  | 33, 2, 26 => mkC priceR33K2N27 ShareR33K2N28.bound27
  | 33, 2, 27 => mkC priceR33K2N28 ShareR33K2N28.bound28
  | 34, 0, 9 => mkC priceR34K0N10 ShareR34K0N20.bound10
  | 34, 0, 10 => mkC priceR34K0N11 ShareR34K0N20.bound11
  | 34, 0, 11 => mkC priceR34K0N12 ShareR34K0N20.bound12
  | 34, 0, 12 => mkC priceR34K0N13 ShareR34K0N20.bound13
  | 34, 0, 13 => mkC priceR34K0N14 ShareR34K0N20.bound14
  | 34, 0, 14 => mkC priceR34K0N15 ShareR34K0N20.bound15
  | 34, 0, 15 => mkC priceR34K0N16 ShareR34K0N20.bound16
  | 34, 0, 16 => mkC priceR34K0N17 ShareR34K0N20.bound17
  | 34, 0, 17 => mkC priceR34K0N18 ShareR34K0N20.bound18
  | 34, 0, 18 => mkC priceR34K0N19 ShareR34K0N20.bound19
  | 34, 0, 19 => mkC priceR34K0N20 ShareR34K0N20.bound20
  | 34, 0, 20 => mkC priceR34K0N21 ShareR34K0N24.bound21
  | 34, 0, 21 => mkC priceR34K0N22 ShareR34K0N24.bound22
  | 34, 0, 22 => mkC priceR34K0N23 ShareR34K0N24.bound23
  | 34, 0, 23 => mkC priceR34K0N24 ShareR34K0N24.bound24
  | 34, 0, 24 => mkC priceR34K0N25 ShareR34K0N28.bound25
  | 34, 0, 25 => mkC priceR34K0N26 ShareR34K0N28.bound26
  | 34, 0, 26 => mkC priceR34K0N27 ShareR34K0N28.bound27
  | 34, 0, 27 => mkC priceR34K0N28 ShareR34K0N28.bound28
  | 34, 1, 9 => mkC priceR34K1N10 ShareR34K1N23.bound10
  | 34, 1, 10 => mkC priceR34K1N11 ShareR34K1N23.bound11
  | 34, 1, 11 => mkC priceR34K1N12 ShareR34K1N23.bound12
  | 34, 1, 12 => mkC priceR34K1N13 ShareR34K1N23.bound13
  | 34, 1, 13 => mkC priceR34K1N14 ShareR34K1N23.bound14
  | 34, 1, 14 => mkC priceR34K1N15 ShareR34K1N23.bound15
  | 34, 1, 15 => mkC priceR34K1N16 ShareR34K1N23.bound16
  | 34, 1, 16 => mkC priceR34K1N17 ShareR34K1N23.bound17
  | 34, 1, 17 => mkC priceR34K1N18 ShareR34K1N23.bound18
  | 34, 1, 18 => mkC priceR34K1N19 ShareR34K1N23.bound19
  | 34, 1, 19 => mkC priceR34K1N20 ShareR34K1N23.bound20
  | 34, 1, 20 => mkC priceR34K1N21 ShareR34K1N23.bound21
  | 34, 1, 21 => mkC priceR34K1N22 ShareR34K1N23.bound22
  | 34, 1, 22 => mkC priceR34K1N23 ShareR34K1N23.bound23
  | 34, 1, 23 => mkC priceR34K1N24 ShareR34K1N28.bound24
  | 34, 1, 24 => mkC priceR34K1N25 ShareR34K1N28.bound25
  | 34, 1, 25 => mkC priceR34K1N26 ShareR34K1N28.bound26
  | 34, 1, 26 => mkC priceR34K1N27 ShareR34K1N28.bound27
  | 34, 1, 27 => mkC priceR34K1N28 ShareR34K1N28.bound28
  | 34, 2, 9 => mkC priceR34K2N10 ShareR34K2N28.bound10
  | 34, 2, 10 => mkC priceR34K2N11 ShareR34K2N28.bound11
  | 34, 2, 11 => mkC priceR34K2N12 ShareR34K2N28.bound12
  | 34, 2, 12 => mkC priceR34K2N13 ShareR34K2N28.bound13
  | 34, 2, 13 => mkC priceR34K2N14 ShareR34K2N28.bound14
  | 34, 2, 14 => mkC priceR34K2N15 ShareR34K2N28.bound15
  | 34, 2, 15 => mkC priceR34K2N16 ShareR34K2N28.bound16
  | 34, 2, 16 => mkC priceR34K2N17 ShareR34K2N28.bound17
  | 34, 2, 17 => mkC priceR34K2N18 ShareR34K2N28.bound18
  | 34, 2, 18 => mkC priceR34K2N19 ShareR34K2N28.bound19
  | 34, 2, 19 => mkC priceR34K2N20 ShareR34K2N28.bound20
  | 34, 2, 20 => mkC priceR34K2N21 ShareR34K2N28.bound21
  | 34, 2, 21 => mkC priceR34K2N22 ShareR34K2N28.bound22
  | 34, 2, 22 => mkC priceR34K2N23 ShareR34K2N28.bound23
  | 34, 2, 23 => mkC priceR34K2N24 ShareR34K2N28.bound24
  | 34, 2, 24 => mkC priceR34K2N25 ShareR34K2N28.bound25
  | 34, 2, 25 => mkC priceR34K2N26 ShareR34K2N28.bound26
  | 34, 2, 26 => mkC priceR34K2N27 ShareR34K2N28.bound27
  | 34, 2, 27 => mkC priceR34K2N28 ShareR34K2N28.bound28
  | 35, 0, 8 => mkC priceR35K0N9 ShareR35K0N19.bound9
  | 35, 0, 9 => mkC priceR35K0N10 ShareR35K0N19.bound10
  | 35, 0, 10 => mkC priceR35K0N11 ShareR35K0N19.bound11
  | 35, 0, 11 => mkC priceR35K0N12 ShareR35K0N19.bound12
  | 35, 0, 12 => mkC priceR35K0N13 ShareR35K0N19.bound13
  | 35, 0, 13 => mkC priceR35K0N14 ShareR35K0N19.bound14
  | 35, 0, 14 => mkC priceR35K0N15 ShareR35K0N19.bound15
  | 35, 0, 15 => mkC priceR35K0N16 ShareR35K0N19.bound16
  | 35, 0, 16 => mkC priceR35K0N17 ShareR35K0N19.bound17
  | 35, 0, 17 => mkC priceR35K0N18 ShareR35K0N19.bound18
  | 35, 0, 18 => mkC priceR35K0N19 ShareR35K0N19.bound19
  | 35, 0, 19 => mkC priceR35K0N20 ShareR35K0N22.bound20
  | 35, 0, 20 => mkC priceR35K0N21 ShareR35K0N22.bound21
  | 35, 0, 21 => mkC priceR35K0N22 ShareR35K0N22.bound22
  | 35, 0, 22 => mkC priceR35K0N23 ShareR35K0N25.bound23
  | 35, 0, 23 => mkC priceR35K0N24 ShareR35K0N25.bound24
  | 35, 0, 24 => mkC priceR35K0N25 ShareR35K0N25.bound25
  | 35, 0, 25 => mkC priceR35K0N26 ShareR35K0N28.bound26
  | 35, 0, 26 => mkC priceR35K0N27 ShareR35K0N28.bound27
  | 35, 0, 27 => mkC priceR35K0N28 ShareR35K0N28.bound28
  | 35, 1, 8 => mkC priceR35K1N9 ShareR35K1N20.bound9
  | 35, 1, 9 => mkC priceR35K1N10 ShareR35K1N20.bound10
  | 35, 1, 10 => mkC priceR35K1N11 ShareR35K1N20.bound11
  | 35, 1, 11 => mkC priceR35K1N12 ShareR35K1N20.bound12
  | 35, 1, 12 => mkC priceR35K1N13 ShareR35K1N20.bound13
  | 35, 1, 13 => mkC priceR35K1N14 ShareR35K1N20.bound14
  | 35, 1, 14 => mkC priceR35K1N15 ShareR35K1N20.bound15
  | 35, 1, 15 => mkC priceR35K1N16 ShareR35K1N20.bound16
  | 35, 1, 16 => mkC priceR35K1N17 ShareR35K1N20.bound17
  | 35, 1, 17 => mkC priceR35K1N18 ShareR35K1N20.bound18
  | 35, 1, 18 => mkC priceR35K1N19 ShareR35K1N20.bound19
  | 35, 1, 19 => mkC priceR35K1N20 ShareR35K1N20.bound20
  | 35, 1, 20 => mkC priceR35K1N21 ShareR35K1N24.bound21
  | 35, 1, 21 => mkC priceR35K1N22 ShareR35K1N24.bound22
  | 35, 1, 22 => mkC priceR35K1N23 ShareR35K1N24.bound23
  | 35, 1, 23 => mkC priceR35K1N24 ShareR35K1N24.bound24
  | 35, 1, 24 => mkC priceR35K1N25 ShareR35K1N28.bound25
  | 35, 1, 25 => mkC priceR35K1N26 ShareR35K1N28.bound26
  | 35, 1, 26 => mkC priceR35K1N27 ShareR35K1N28.bound27
  | 35, 1, 27 => mkC priceR35K1N28 ShareR35K1N28.bound28
  | 35, 2, 8 => mkC priceR35K2N9 ShareR35K2N28.bound9
  | 35, 2, 9 => mkC priceR35K2N10 ShareR35K2N28.bound10
  | 35, 2, 10 => mkC priceR35K2N11 ShareR35K2N28.bound11
  | 35, 2, 11 => mkC priceR35K2N12 ShareR35K2N28.bound12
  | 35, 2, 12 => mkC priceR35K2N13 ShareR35K2N28.bound13
  | 35, 2, 13 => mkC priceR35K2N14 ShareR35K2N28.bound14
  | 35, 2, 14 => mkC priceR35K2N15 ShareR35K2N28.bound15
  | 35, 2, 15 => mkC priceR35K2N16 ShareR35K2N28.bound16
  | 35, 2, 16 => mkC priceR35K2N17 ShareR35K2N28.bound17
  | 35, 2, 17 => mkC priceR35K2N18 ShareR35K2N28.bound18
  | 35, 2, 18 => mkC priceR35K2N19 ShareR35K2N28.bound19
  | 35, 2, 19 => mkC priceR35K2N20 ShareR35K2N28.bound20
  | 35, 2, 20 => mkC priceR35K2N21 ShareR35K2N28.bound21
  | 35, 2, 21 => mkC priceR35K2N22 ShareR35K2N28.bound22
  | 35, 2, 22 => mkC priceR35K2N23 ShareR35K2N28.bound23
  | 35, 2, 23 => mkC priceR35K2N24 ShareR35K2N28.bound24
  | 35, 2, 24 => mkC priceR35K2N25 ShareR35K2N28.bound25
  | 35, 2, 25 => mkC priceR35K2N26 ShareR35K2N28.bound26
  | 35, 2, 26 => mkC priceR35K2N27 ShareR35K2N28.bound27
  | 35, 2, 27 => mkC priceR35K2N28 ShareR35K2N28.bound28
  | 36, 0, 10 => mkC priceR36K0N11 ShareR36K0N28.bound11
  | 36, 0, 11 => mkC priceR36K0N12 ShareR36K0N28.bound12
  | 36, 0, 12 => mkC priceR36K0N13 ShareR36K0N28.bound13
  | 36, 0, 13 => mkC priceR36K0N14 ShareR36K0N28.bound14
  | 36, 0, 14 => mkC priceR36K0N15 ShareR36K0N28.bound15
  | 36, 0, 15 => mkC priceR36K0N16 ShareR36K0N28.bound16
  | 36, 0, 16 => mkC priceR36K0N17 ShareR36K0N28.bound17
  | 36, 0, 17 => mkC priceR36K0N18 ShareR36K0N28.bound18
  | 36, 0, 18 => mkC priceR36K0N19 ShareR36K0N28.bound19
  | 36, 0, 19 => mkC priceR36K0N20 ShareR36K0N28.bound20
  | 36, 0, 20 => mkC priceR36K0N21 ShareR36K0N28.bound21
  | 36, 0, 21 => mkC priceR36K0N22 ShareR36K0N28.bound22
  | 36, 0, 22 => mkC priceR36K0N23 ShareR36K0N28.bound23
  | 36, 0, 23 => mkC priceR36K0N24 ShareR36K0N28.bound24
  | 36, 0, 24 => mkC priceR36K0N25 ShareR36K0N28.bound25
  | 36, 0, 25 => mkC priceR36K0N26 ShareR36K0N28.bound26
  | 36, 0, 26 => mkC priceR36K0N27 ShareR36K0N28.bound27
  | 36, 0, 27 => mkC priceR36K0N28 ShareR36K0N28.bound28
  | 36, 1, 10 => mkC priceR36K1N11 ShareR36K1N28.bound11
  | 36, 1, 11 => mkC priceR36K1N12 ShareR36K1N28.bound12
  | 36, 1, 12 => mkC priceR36K1N13 ShareR36K1N28.bound13
  | 36, 1, 13 => mkC priceR36K1N14 ShareR36K1N28.bound14
  | 36, 1, 14 => mkC priceR36K1N15 ShareR36K1N28.bound15
  | 36, 1, 15 => mkC priceR36K1N16 ShareR36K1N28.bound16
  | 36, 1, 16 => mkC priceR36K1N17 ShareR36K1N28.bound17
  | 36, 1, 17 => mkC priceR36K1N18 ShareR36K1N28.bound18
  | 36, 1, 18 => mkC priceR36K1N19 ShareR36K1N28.bound19
  | 36, 1, 19 => mkC priceR36K1N20 ShareR36K1N28.bound20
  | 36, 1, 20 => mkC priceR36K1N21 ShareR36K1N28.bound21
  | 36, 1, 21 => mkC priceR36K1N22 ShareR36K1N28.bound22
  | 36, 1, 22 => mkC priceR36K1N23 ShareR36K1N28.bound23
  | 36, 1, 23 => mkC priceR36K1N24 ShareR36K1N28.bound24
  | 36, 1, 24 => mkC priceR36K1N25 ShareR36K1N28.bound25
  | 36, 1, 25 => mkC priceR36K1N26 ShareR36K1N28.bound26
  | 36, 1, 26 => mkC priceR36K1N27 ShareR36K1N28.bound27
  | 36, 1, 27 => mkC priceR36K1N28 ShareR36K1N28.bound28
  | 36, 2, 10 => mkC priceR36K2N11 ShareR36K2N28.bound11
  | 36, 2, 11 => mkC priceR36K2N12 ShareR36K2N28.bound12
  | 36, 2, 12 => mkC priceR36K2N13 ShareR36K2N28.bound13
  | 36, 2, 13 => mkC priceR36K2N14 ShareR36K2N28.bound14
  | 36, 2, 14 => mkC priceR36K2N15 ShareR36K2N28.bound15
  | 36, 2, 15 => mkC priceR36K2N16 ShareR36K2N28.bound16
  | 36, 2, 16 => mkC priceR36K2N17 ShareR36K2N28.bound17
  | 36, 2, 17 => mkC priceR36K2N18 ShareR36K2N28.bound18
  | 36, 2, 18 => mkC priceR36K2N19 ShareR36K2N28.bound19
  | 36, 2, 19 => mkC priceR36K2N20 ShareR36K2N28.bound20
  | 36, 2, 20 => mkC priceR36K2N21 ShareR36K2N28.bound21
  | 36, 2, 21 => mkC priceR36K2N22 ShareR36K2N28.bound22
  | 36, 2, 22 => mkC priceR36K2N23 ShareR36K2N28.bound23
  | 36, 2, 23 => mkC priceR36K2N24 ShareR36K2N28.bound24
  | 36, 2, 24 => mkC priceR36K2N25 ShareR36K2N28.bound25
  | 36, 2, 25 => mkC priceR36K2N26 ShareR36K2N28.bound26
  | 36, 2, 26 => mkC priceR36K2N27 ShareR36K2N28.bound27
  | 36, 2, 27 => mkC priceR36K2N28 ShareR36K2N28.bound28
  | 37, 0, 10 => mkC priceR37K0N11 ShareR37K0N28.bound11
  | 37, 0, 11 => mkC priceR37K0N12 ShareR37K0N28.bound12
  | 37, 0, 12 => mkC priceR37K0N13 ShareR37K0N28.bound13
  | 37, 0, 13 => mkC priceR37K0N14 ShareR37K0N28.bound14
  | 37, 0, 14 => mkC priceR37K0N15 ShareR37K0N28.bound15
  | 37, 0, 15 => mkC priceR37K0N16 ShareR37K0N28.bound16
  | 37, 0, 16 => mkC priceR37K0N17 ShareR37K0N28.bound17
  | 37, 0, 17 => mkC priceR37K0N18 ShareR37K0N28.bound18
  | 37, 0, 18 => mkC priceR37K0N19 ShareR37K0N28.bound19
  | 37, 0, 19 => mkC priceR37K0N20 ShareR37K0N28.bound20
  | 37, 0, 20 => mkC priceR37K0N21 ShareR37K0N28.bound21
  | 37, 0, 21 => mkC priceR37K0N22 ShareR37K0N28.bound22
  | 37, 0, 22 => mkC priceR37K0N23 ShareR37K0N28.bound23
  | 37, 0, 23 => mkC priceR37K0N24 ShareR37K0N28.bound24
  | 37, 0, 24 => mkC priceR37K0N25 ShareR37K0N28.bound25
  | 37, 0, 25 => mkC priceR37K0N26 ShareR37K0N28.bound26
  | 37, 0, 26 => mkC priceR37K0N27 ShareR37K0N28.bound27
  | 37, 0, 27 => mkC priceR37K0N28 ShareR37K0N28.bound28
  | 37, 1, 10 => mkC priceR37K1N11 ShareR37K1N28.bound11
  | 37, 1, 11 => mkC priceR37K1N12 ShareR37K1N28.bound12
  | 37, 1, 12 => mkC priceR37K1N13 ShareR37K1N28.bound13
  | 37, 1, 13 => mkC priceR37K1N14 ShareR37K1N28.bound14
  | 37, 1, 14 => mkC priceR37K1N15 ShareR37K1N28.bound15
  | 37, 1, 15 => mkC priceR37K1N16 ShareR37K1N28.bound16
  | 37, 1, 16 => mkC priceR37K1N17 ShareR37K1N28.bound17
  | 37, 1, 17 => mkC priceR37K1N18 ShareR37K1N28.bound18
  | 37, 1, 18 => mkC priceR37K1N19 ShareR37K1N28.bound19
  | 37, 1, 19 => mkC priceR37K1N20 ShareR37K1N28.bound20
  | 37, 1, 20 => mkC priceR37K1N21 ShareR37K1N28.bound21
  | 37, 1, 21 => mkC priceR37K1N22 ShareR37K1N28.bound22
  | 37, 1, 22 => mkC priceR37K1N23 ShareR37K1N28.bound23
  | 37, 1, 23 => mkC priceR37K1N24 ShareR37K1N28.bound24
  | 37, 1, 24 => mkC priceR37K1N25 ShareR37K1N28.bound25
  | 37, 1, 25 => mkC priceR37K1N26 ShareR37K1N28.bound26
  | 37, 1, 26 => mkC priceR37K1N27 ShareR37K1N28.bound27
  | 37, 1, 27 => mkC priceR37K1N28 ShareR37K1N28.bound28
  | 37, 2, 10 => mkC priceR37K2N11 ShareR37K2N28.bound11
  | 37, 2, 11 => mkC priceR37K2N12 ShareR37K2N28.bound12
  | 37, 2, 12 => mkC priceR37K2N13 ShareR37K2N28.bound13
  | 37, 2, 13 => mkC priceR37K2N14 ShareR37K2N28.bound14
  | 37, 2, 14 => mkC priceR37K2N15 ShareR37K2N28.bound15
  | 37, 2, 15 => mkC priceR37K2N16 ShareR37K2N28.bound16
  | 37, 2, 16 => mkC priceR37K2N17 ShareR37K2N28.bound17
  | 37, 2, 17 => mkC priceR37K2N18 ShareR37K2N28.bound18
  | 37, 2, 18 => mkC priceR37K2N19 ShareR37K2N28.bound19
  | 37, 2, 19 => mkC priceR37K2N20 ShareR37K2N28.bound20
  | 37, 2, 20 => mkC priceR37K2N21 ShareR37K2N28.bound21
  | 37, 2, 21 => mkC priceR37K2N22 ShareR37K2N28.bound22
  | 37, 2, 22 => mkC priceR37K2N23 ShareR37K2N28.bound23
  | 37, 2, 23 => mkC priceR37K2N24 ShareR37K2N28.bound24
  | 37, 2, 24 => mkC priceR37K2N25 ShareR37K2N28.bound25
  | 37, 2, 25 => mkC priceR37K2N26 ShareR37K2N28.bound26
  | 37, 2, 26 => mkC priceR37K2N27 ShareR37K2N28.bound27
  | 37, 2, 27 => mkC priceR37K2N28 ShareR37K2N28.bound28
  | 38, 0, 10 => mkC priceR38K0N11 ShareR38K0N28.bound11
  | 38, 0, 11 => mkC priceR38K0N12 ShareR38K0N28.bound12
  | 38, 0, 12 => mkC priceR38K0N13 ShareR38K0N28.bound13
  | 38, 0, 13 => mkC priceR38K0N14 ShareR38K0N28.bound14
  | 38, 0, 14 => mkC priceR38K0N15 ShareR38K0N28.bound15
  | 38, 0, 15 => mkC priceR38K0N16 ShareR38K0N28.bound16
  | 38, 0, 16 => mkC priceR38K0N17 ShareR38K0N28.bound17
  | 38, 0, 17 => mkC priceR38K0N18 ShareR38K0N28.bound18
  | 38, 0, 18 => mkC priceR38K0N19 ShareR38K0N28.bound19
  | 38, 0, 19 => mkC priceR38K0N20 ShareR38K0N28.bound20
  | 38, 0, 20 => mkC priceR38K0N21 ShareR38K0N28.bound21
  | 38, 0, 21 => mkC priceR38K0N22 ShareR38K0N28.bound22
  | 38, 0, 22 => mkC priceR38K0N23 ShareR38K0N28.bound23
  | 38, 0, 23 => mkC priceR38K0N24 ShareR38K0N28.bound24
  | 38, 0, 24 => mkC priceR38K0N25 ShareR38K0N28.bound25
  | 38, 0, 25 => mkC priceR38K0N26 ShareR38K0N28.bound26
  | 38, 0, 26 => mkC priceR38K0N27 ShareR38K0N28.bound27
  | 38, 0, 27 => mkC priceR38K0N28 ShareR38K0N28.bound28
  | 38, 1, 10 => mkC priceR38K1N11 ShareR38K1N28.bound11
  | 38, 1, 11 => mkC priceR38K1N12 ShareR38K1N28.bound12
  | 38, 1, 12 => mkC priceR38K1N13 ShareR38K1N28.bound13
  | 38, 1, 13 => mkC priceR38K1N14 ShareR38K1N28.bound14
  | 38, 1, 14 => mkC priceR38K1N15 ShareR38K1N28.bound15
  | 38, 1, 15 => mkC priceR38K1N16 ShareR38K1N28.bound16
  | 38, 1, 16 => mkC priceR38K1N17 ShareR38K1N28.bound17
  | 38, 1, 17 => mkC priceR38K1N18 ShareR38K1N28.bound18
  | 38, 1, 18 => mkC priceR38K1N19 ShareR38K1N28.bound19
  | 38, 1, 19 => mkC priceR38K1N20 ShareR38K1N28.bound20
  | 38, 1, 20 => mkC priceR38K1N21 ShareR38K1N28.bound21
  | 38, 1, 21 => mkC priceR38K1N22 ShareR38K1N28.bound22
  | 38, 1, 22 => mkC priceR38K1N23 ShareR38K1N28.bound23
  | 38, 1, 23 => mkC priceR38K1N24 ShareR38K1N28.bound24
  | 38, 1, 24 => mkC priceR38K1N25 ShareR38K1N28.bound25
  | 38, 1, 25 => mkC priceR38K1N26 ShareR38K1N28.bound26
  | 38, 1, 26 => mkC priceR38K1N27 ShareR38K1N28.bound27
  | 38, 1, 27 => mkC priceR38K1N28 ShareR38K1N28.bound28
  | 38, 2, 10 => mkC priceR38K2N11 ShareR38K2N28.bound11
  | 38, 2, 11 => mkC priceR38K2N12 ShareR38K2N28.bound12
  | 38, 2, 12 => mkC priceR38K2N13 ShareR38K2N28.bound13
  | 38, 2, 13 => mkC priceR38K2N14 ShareR38K2N28.bound14
  | 38, 2, 14 => mkC priceR38K2N15 ShareR38K2N28.bound15
  | 38, 2, 15 => mkC priceR38K2N16 ShareR38K2N28.bound16
  | 38, 2, 16 => mkC priceR38K2N17 ShareR38K2N28.bound17
  | 38, 2, 17 => mkC priceR38K2N18 ShareR38K2N28.bound18
  | 38, 2, 18 => mkC priceR38K2N19 ShareR38K2N28.bound19
  | 38, 2, 19 => mkC priceR38K2N20 ShareR38K2N28.bound20
  | 38, 2, 20 => mkC priceR38K2N21 ShareR38K2N28.bound21
  | 38, 2, 21 => mkC priceR38K2N22 ShareR38K2N28.bound22
  | 38, 2, 22 => mkC priceR38K2N23 ShareR38K2N28.bound23
  | 38, 2, 23 => mkC priceR38K2N24 ShareR38K2N28.bound24
  | 38, 2, 24 => mkC priceR38K2N25 ShareR38K2N28.bound25
  | 38, 2, 25 => mkC priceR38K2N26 ShareR38K2N28.bound26
  | 38, 2, 26 => mkC priceR38K2N27 ShareR38K2N28.bound27
  | 38, 2, 27 => mkC priceR38K2N28 ShareR38K2N28.bound28
  | 39, 0, 10 => mkC priceR39K0N11 ShareR39K0N28.bound11
  | 39, 0, 11 => mkC priceR39K0N12 ShareR39K0N28.bound12
  | 39, 0, 12 => mkC priceR39K0N13 ShareR39K0N28.bound13
  | 39, 0, 13 => mkC priceR39K0N14 ShareR39K0N28.bound14
  | 39, 0, 14 => mkC priceR39K0N15 ShareR39K0N28.bound15
  | 39, 0, 15 => mkC priceR39K0N16 ShareR39K0N28.bound16
  | 39, 0, 16 => mkC priceR39K0N17 ShareR39K0N28.bound17
  | 39, 0, 17 => mkC priceR39K0N18 ShareR39K0N28.bound18
  | 39, 0, 18 => mkC priceR39K0N19 ShareR39K0N28.bound19
  | 39, 0, 19 => mkC priceR39K0N20 ShareR39K0N28.bound20
  | 39, 0, 20 => mkC priceR39K0N21 ShareR39K0N28.bound21
  | 39, 0, 21 => mkC priceR39K0N22 ShareR39K0N28.bound22
  | 39, 0, 22 => mkC priceR39K0N23 ShareR39K0N28.bound23
  | 39, 0, 23 => mkC priceR39K0N24 ShareR39K0N28.bound24
  | 39, 0, 24 => mkC priceR39K0N25 ShareR39K0N28.bound25
  | 39, 0, 25 => mkC priceR39K0N26 ShareR39K0N28.bound26
  | 39, 0, 26 => mkC priceR39K0N27 ShareR39K0N28.bound27
  | 39, 0, 27 => mkC priceR39K0N28 ShareR39K0N28.bound28
  | 39, 1, 10 => mkC priceR39K1N11 ShareR39K1N28.bound11
  | 39, 1, 11 => mkC priceR39K1N12 ShareR39K1N28.bound12
  | 39, 1, 12 => mkC priceR39K1N13 ShareR39K1N28.bound13
  | 39, 1, 13 => mkC priceR39K1N14 ShareR39K1N28.bound14
  | 39, 1, 14 => mkC priceR39K1N15 ShareR39K1N28.bound15
  | 39, 1, 15 => mkC priceR39K1N16 ShareR39K1N28.bound16
  | 39, 1, 16 => mkC priceR39K1N17 ShareR39K1N28.bound17
  | 39, 1, 17 => mkC priceR39K1N18 ShareR39K1N28.bound18
  | 39, 1, 18 => mkC priceR39K1N19 ShareR39K1N28.bound19
  | 39, 1, 19 => mkC priceR39K1N20 ShareR39K1N28.bound20
  | 39, 1, 20 => mkC priceR39K1N21 ShareR39K1N28.bound21
  | 39, 1, 21 => mkC priceR39K1N22 ShareR39K1N28.bound22
  | 39, 1, 22 => mkC priceR39K1N23 ShareR39K1N28.bound23
  | 39, 1, 23 => mkC priceR39K1N24 ShareR39K1N28.bound24
  | 39, 1, 24 => mkC priceR39K1N25 ShareR39K1N28.bound25
  | 39, 1, 25 => mkC priceR39K1N26 ShareR39K1N28.bound26
  | 39, 1, 26 => mkC priceR39K1N27 ShareR39K1N28.bound27
  | 39, 1, 27 => mkC priceR39K1N28 ShareR39K1N28.bound28
  | 39, 2, 10 => mkC priceR39K2N11 ShareR39K2N28.bound11
  | 39, 2, 11 => mkC priceR39K2N12 ShareR39K2N28.bound12
  | 39, 2, 12 => mkC priceR39K2N13 ShareR39K2N28.bound13
  | 39, 2, 13 => mkC priceR39K2N14 ShareR39K2N28.bound14
  | 39, 2, 14 => mkC priceR39K2N15 ShareR39K2N28.bound15
  | 39, 2, 15 => mkC priceR39K2N16 ShareR39K2N28.bound16
  | 39, 2, 16 => mkC priceR39K2N17 ShareR39K2N28.bound17
  | 39, 2, 17 => mkC priceR39K2N18 ShareR39K2N28.bound18
  | 39, 2, 18 => mkC priceR39K2N19 ShareR39K2N28.bound19
  | 39, 2, 19 => mkC priceR39K2N20 ShareR39K2N28.bound20
  | 39, 2, 20 => mkC priceR39K2N21 ShareR39K2N28.bound21
  | 39, 2, 21 => mkC priceR39K2N22 ShareR39K2N28.bound22
  | 39, 2, 22 => mkC priceR39K2N23 ShareR39K2N28.bound23
  | 39, 2, 23 => mkC priceR39K2N24 ShareR39K2N28.bound24
  | 39, 2, 24 => mkC priceR39K2N25 ShareR39K2N28.bound25
  | 39, 2, 25 => mkC priceR39K2N26 ShareR39K2N28.bound26
  | 39, 2, 26 => mkC priceR39K2N27 ShareR39K2N28.bound27
  | 39, 2, 27 => mkC priceR39K2N28 ShareR39K2N28.bound28
  | _, _, _ => none

theorem sharedComplete : SharedComplete sharedRows := by decide +kernel

theorem sharedSum : sharedTotal sharedRows = 89609654 := by decide +kernel

theorem weightedProjection : pooled projected ≤ 89609654 := by
  have h := sharedProjection sharedRows sharedComplete
  rw [sharedSum] at h
  exact_mod_cast h

#print axioms weightedProjection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
