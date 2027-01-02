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
import Uniform2754ChainLateProofDpSharedCheck37K0
import Uniform2754ChainLateProofDpSharedCheck38K0
import Uniform2754ChainLateProofDpSharedCheck39K0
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

private def nthSC : List SharedCharge → ℕ → Option SharedCharge
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthSC xs n

private def pick (lo i : ℕ) (xs : List SharedCharge) : Option SharedCharge :=
  if lo ≤ i then nthSC xs (i - lo) else none

open ShareR32K0N17 ShareR32K0N19 ShareR32K0N21 ShareR32K0N22 ShareR32K0N23 ShareR32K0N24 ShareR32K0N26 ShareR32K0N28 in
private def r32_0 : List SharedCharge := [
  mkEC 0 okE32K2 9 3 1233 bound10,
  mkEC 0 okE32K2 10 4 8608 bound11,
  mkEC 0 okE32K2 11 5 30369 bound12,
  mkEC 0 okE32K2 12 6 71887 bound13,
  mkEC 0 okE32K2 13 7 135575 bound14,
  mkEC 0 okE32K2 14 8 234257 bound15,
  mkEC 0 okE32K2 15 9 374434 bound16,
  mkEC 0 okE32K2 16 10 558337 bound17,
  mkEC 0 okE32K2 17 1 1433307 bound18,
  mkEC 0 okE32K2 18 2 1684812 bound19,
  mkEC 0 okE32K1 19 9 3284626 bound20,
  mkEC 0 okE32K1 20 10 3177750 bound21,
  mkEC 0 okE32K1 21 8 3753269 bound22,
  mkEC 0 okE32K1 22 5 4050449 bound23,
  mkEC 0 okE32K1 23 4 4021688 bound24,
  mkEC 0 okE32K1 24 1 4725791 bound25,
  mkEC 0 okE32K1 25 2 3155709 bound26,
  mkEC 0 okE32K0 26 17 3176777 bound27,
  mkEC 0 okE32K1 27 0 1884962 bound28]
open ShareR32K1N19 ShareR32K1N22 ShareR32K1N24 ShareR32K1N26 ShareR32K1N28 in
private def r32_1 : List SharedCharge := [
  mkEC 1 okE32K1 9 11 343 bound10,
  mkEC 1 okE32K1 10 12 2641 bound11,
  mkEC 1 okE32K1 11 13 10314 bound12,
  mkEC 1 okE32K1 12 14 27099 bound13,
  mkEC 1 okE32K1 13 15 53732 bound14,
  mkEC 1 okE32K1 14 16 90087 bound15,
  mkEC 1 okE32K1 15 17 139839 bound16,
  mkEC 1 okE32K2 16 0 201289 bound17,
  mkEC 1 okE32K2 17 1 271197 bound18,
  mkEC 1 okE32K2 18 2 343913 bound19,
  mkEC 1 okE32K1 19 6 1043035 bound20,
  mkEC 1 okE32K1 20 7 1056774 bound21,
  mkEC 1 okE32K1 21 8 1015416 bound22,
  mkEC 1 okE32K1 22 3 1590222 bound23,
  mkEC 1 okE32K1 23 4 1313796 bound24,
  mkEC 1 okE32K1 24 1 1720074 bound25,
  mkEC 1 okE32K1 25 2 1245471 bound26,
  mkEC 1 okE32K0 26 17 1396919 bound27,
  mkEC 1 okE32K1 27 0 899540 bound28]
open ShareR32K2N28 in
private def r32_2 : List SharedCharge := [
  mkEC 2 okE32K0 9 0 120 bound10,
  mkEC 2 okE32K0 10 1 1003 bound11,
  mkEC 2 okE32K0 11 2 4289 bound12,
  mkEC 2 okE32K0 12 3 12373 bound13,
  mkEC 2 okE32K0 13 4 26979 bound14,
  mkEC 2 okE32K0 14 5 47332 bound15,
  mkEC 2 okE32K0 15 6 69494 bound16,
  mkEC 2 okE32K0 16 7 87734 bound17,
  mkEC 2 okE32K0 17 8 97147 bound18,
  mkEC 2 okE32K0 18 9 97502 bound19,
  mkEC 2 okE32K0 19 10 92734 bound20,
  mkEC 2 okE32K0 20 11 82530 bound21,
  mkEC 2 okE32K0 21 12 69510 bound22,
  mkEC 2 okE32K0 22 13 55673 bound23,
  mkEC 2 okE32K0 23 14 42532 bound24,
  mkEC 2 okE32K0 24 15 31047 bound25,
  mkEC 2 okE32K0 25 16 21693 bound26,
  mkEC 2 okE32K0 26 17 14535 bound27,
  mkEC 2 okE32K1 27 0 9356 bound28]
open ShareR33K0N18 ShareR33K0N20 ShareR33K0N22 ShareR33K0N24 ShareR33K0N26 ShareR33K0N28 in
private def r33_0 : List SharedCharge := [
  mkEC 0 okE33K2 9 7 790 bound10,
  mkEC 0 okE33K2 10 8 5619 bound11,
  mkEC 0 okE33K2 11 9 20220 bound12,
  mkEC 0 okE33K2 12 10 48823 bound13,
  mkEC 0 okE33K2 13 11 89599 bound14,
  mkEC 0 okE33K2 14 12 147036 bound15,
  mkEC 0 okE33K2 15 13 221491 bound16,
  mkEC 0 okE33K2 16 14 311030 bound17,
  mkEC 0 okE33K2 17 15 409006 bound18,
  mkEC 0 okE33K2 18 5 900730 bound19,
  mkEC 0 okE33K2 19 6 956010 bound20,
  mkEC 0 okE33K1 20 9 1644880 bound21,
  mkEC 0 okE33K1 21 10 1460985 bound22,
  mkEC 0 okE33K1 22 7 2047155 bound23,
  mkEC 0 okE33K1 23 8 1561195 bound24,
  mkEC 0 okE33K1 24 1 1835430 bound25,
  mkEC 0 okE33K1 25 2 1225401 bound26,
  mkEC 0 okE33K0 26 17 1237277 bound27,
  mkEC 0 okE33K1 27 0 733984 bound28]
open ShareR33K1N21 ShareR33K1N25 ShareR33K1N28 in
private def r33_1 : List SharedCharge := [
  mkEC 1 okE33K1 9 11 323 bound10,
  mkEC 1 okE33K1 10 12 2557 bound11,
  mkEC 1 okE33K1 11 13 10294 bound12,
  mkEC 1 okE33K1 12 14 27879 bound13,
  mkEC 1 okE33K1 13 15 56981 bound14,
  mkEC 1 okE33K1 14 16 93587 bound15,
  mkEC 1 okE33K1 15 17 135020 bound16,
  mkEC 1 okE33K2 16 0 181055 bound17,
  mkEC 1 okE33K2 17 1 225806 bound18,
  mkEC 1 okE33K2 18 2 264454 bound19,
  mkEC 1 okE33K2 19 3 292229 bound20,
  mkEC 1 okE33K2 20 4 305576 bound21,
  mkEC 1 okE33K1 21 3 976157 bound22,
  mkEC 1 okE33K1 22 4 827291 bound23,
  mkEC 1 okE33K1 23 5 668310 bound24,
  mkEC 1 okE33K1 24 6 515777 bound25,
  mkEC 1 okE33K0 25 16 813396 bound26,
  mkEC 1 okE33K0 26 17 545336 bound27,
  mkEC 1 okE33K1 27 0 351127 bound28]
open ShareR33K2N28 in
private def r33_2 : List SharedCharge := [
  mkEC 2 okE33K0 9 0 48 bound10,
  mkEC 2 okE33K0 10 1 393 bound11,
  mkEC 2 okE33K0 11 2 1679 bound12,
  mkEC 2 okE33K0 12 3 4841 bound13,
  mkEC 2 okE33K0 13 4 10554 bound14,
  mkEC 2 okE33K0 14 5 18514 bound15,
  mkEC 2 okE33K0 15 6 27180 bound16,
  mkEC 2 okE33K0 16 7 34312 bound17,
  mkEC 2 okE33K0 17 8 37990 bound18,
  mkEC 2 okE33K0 18 9 38127 bound19,
  mkEC 2 okE33K0 19 10 36260 bound20,
  mkEC 2 okE33K0 20 11 32268 bound21,
  mkEC 2 okE33K0 21 12 27176 bound22,
  mkEC 2 okE33K0 22 13 21764 bound23,
  mkEC 2 okE33K0 23 14 16627 bound24,
  mkEC 2 okE33K0 24 15 12136 bound25,
  mkEC 2 okE33K0 25 16 8480 bound26,
  mkEC 2 okE33K0 26 17 5682 bound27,
  mkEC 2 okE33K1 27 0 3657 bound28]
open ShareR34K0N20 ShareR34K0N24 ShareR34K0N28 in
private def r34_0 : List SharedCharge := [
  mkEC 0 okE34K2 9 1 529 bound10,
  mkEC 0 okE34K2 10 2 3891 bound11,
  mkEC 0 okE34K2 11 3 14477 bound12,
  mkEC 0 okE34K2 12 4 36145 bound13,
  mkEC 0 okE34K2 13 5 67972 bound14,
  mkEC 0 okE34K2 14 6 103735 bound15,
  mkEC 0 okE34K2 15 7 144541 bound16,
  mkEC 0 okE34K2 16 8 185428 bound17,
  mkEC 0 okE34K2 17 9 222482 bound18,
  mkEC 0 okE34K2 18 10 250526 bound19,
  mkEC 0 okE34K2 19 11 266058 bound20,
  mkEC 0 okE34K1 20 1 868389 bound21,
  mkEC 0 okE34K1 21 2 731994 bound22,
  mkEC 0 okE34K1 22 3 586472 bound23,
  mkEC 0 okE34K1 23 4 447659 bound24,
  mkEC 0 okE34K0 24 15 907126 bound25,
  mkEC 0 okE34K0 25 16 585530 bound26,
  mkEC 0 okE34K0 26 17 362185 bound27,
  mkEC 0 okE34K1 27 0 215069 bound28]
open ShareR34K1N23 ShareR34K1N28 in
private def r34_1 : List SharedCharge := [
  mkEC 1 okE34K1 9 5 202 bound10,
  mkEC 1 okE34K1 10 6 1636 bound11,
  mkEC 1 okE34K1 11 7 6753 bound12,
  mkEC 1 okE34K1 12 8 18755 bound13,
  mkEC 1 okE34K1 13 9 39318 bound14,
  mkEC 1 okE34K1 14 10 66238 bound15,
  mkEC 1 okE34K1 15 11 93290 bound16,
  mkEC 1 okE34K1 16 12 118500 bound17,
  mkEC 1 okE34K1 17 13 140394 bound18,
  mkEC 1 okE34K1 18 14 155120 bound19,
  mkEC 1 okE34K1 19 15 161548 bound20,
  mkEC 1 okE34K1 20 16 159207 bound21,
  mkEC 1 okE34K1 21 17 148831 bound22,
  mkEC 1 okE34K2 22 0 132307 bound23,
  mkEC 1 okE34K0 23 14 459736 bound24,
  mkEC 1 okE34K0 24 15 336207 bound25,
  mkEC 1 okE34K0 25 16 235261 bound26,
  mkEC 1 okE34K0 26 17 157815 bound27,
  mkEC 1 okE34K1 27 0 101659 bound28]
open ShareR34K2N28 in
private def r34_2 : List SharedCharge := [
  mkEC 2 okE34K0 9 0 15 bound10,
  mkEC 2 okE34K0 10 1 114 bound11,
  mkEC 2 okE34K0 11 2 483 bound12,
  mkEC 2 okE34K0 12 3 1390 bound13,
  mkEC 2 okE34K0 13 4 3030 bound14,
  mkEC 2 okE34K0 14 5 5315 bound15,
  mkEC 2 okE34K0 15 6 7803 bound16,
  mkEC 2 okE34K0 16 7 9851 bound17,
  mkEC 2 okE34K0 17 8 10908 bound18,
  mkEC 2 okE34K0 18 9 10948 bound19,
  mkEC 2 okE34K0 19 10 10414 bound20,
  mkEC 2 okE34K0 20 11 9270 bound21,
  mkEC 2 okE34K0 21 12 7810 bound22,
  mkEC 2 okE34K0 22 13 6257 bound23,
  mkEC 2 okE34K0 23 14 4781 bound24,
  mkEC 2 okE34K0 24 15 3491 bound25,
  mkEC 2 okE34K0 25 16 2440 bound26,
  mkEC 2 okE34K0 26 17 1636 bound27,
  mkEC 2 okE34K1 27 0 1054 bound28]
open ShareR35K0N19 ShareR35K0N22 ShareR35K0N25 ShareR35K0N28 in
private def r35_0 : List SharedCharge := [
  mkEC 0 okE35K2 8 6 538 bound9,
  mkEC 0 okE35K2 9 7 4050 bound10,
  mkEC 0 okE35K2 10 8 15470 bound11,
  mkEC 0 okE35K2 11 9 39731 bound12,
  mkEC 0 okE35K2 12 10 76934 bound13,
  mkEC 0 okE35K2 13 11 121336 bound14,
  mkEC 0 okE35K2 14 12 174811 bound15,
  mkEC 0 okE35K2 15 13 229808 bound16,
  mkEC 0 okE35K2 16 14 280865 bound17,
  mkEC 0 okE35K2 17 15 321166 bound18,
  mkEC 0 okE35K2 18 16 344641 bound19,
  mkEC 0 okE35K1 19 9 859052 bound20,
  mkEC 0 okE35K1 20 10 751019 bound21,
  mkEC 0 okE35K1 21 11 622278 bound22,
  mkEC 0 okE35K1 22 2 1106732 bound23,
  mkEC 0 okE35K1 23 3 780552 bound24,
  mkEC 0 okE35K1 24 4 525449 bound25,
  mkEC 0 okE35K0 25 17 713536 bound26,
  mkEC 0 okE35K1 26 0 420839 bound27,
  mkEC 0 okE35K1 27 1 238191 bound28]
open ShareR35K1N20 ShareR35K1N24 ShareR35K1N28 in
private def r35_1 : List SharedCharge := [
  mkEC 1 okE35K1 8 12 86 bound9,
  mkEC 1 okE35K1 9 13 688 bound10,
  mkEC 1 okE35K1 10 14 2831 bound11,
  mkEC 1 okE35K1 11 15 7866 bound12,
  mkEC 1 okE35K1 12 16 16519 bound13,
  mkEC 1 okE35K1 13 17 27898 bound14,
  mkEC 1 okE35K2 14 0 41629 bound15,
  mkEC 1 okE35K2 15 1 57375 bound16,
  mkEC 1 okE35K2 16 2 73036 bound17,
  mkEC 1 okE35K2 17 3 87015 bound18,
  mkEC 1 okE35K2 18 4 97401 bound19,
  mkEC 1 okE35K2 19 5 102766 bound20,
  mkEC 1 okE35K1 20 5 356145 bound21,
  mkEC 1 okE35K1 21 6 305656 bound22,
  mkEC 1 okE35K1 22 7 249378 bound23,
  mkEC 1 okE35K1 23 8 193920 bound24,
  mkEC 1 okE35K0 24 16 428564 bound25,
  mkEC 1 okE35K0 25 17 285985 bound26,
  mkEC 1 okE35K1 26 0 182898 bound27,
  mkEC 1 okE35K1 27 1 112284 bound28]
open ShareR35K2N28 in
private def r35_2 : List SharedCharge := [
  mkEC 2 okE35K0 8 0 20 bound9,
  mkEC 2 okE35K0 9 1 159 bound10,
  mkEC 2 okE35K0 10 2 693 bound11,
  mkEC 2 okE35K0 11 3 2056 bound12,
  mkEC 2 okE35K0 12 4 4621 bound13,
  mkEC 2 okE35K0 13 5 8366 bound14,
  mkEC 2 okE35K0 14 6 12684 bound15,
  mkEC 2 okE35K0 15 7 16542 bound16,
  mkEC 2 okE35K0 16 8 18925 bound17,
  mkEC 2 okE35K0 17 9 19387 bound18,
  mkEC 2 okE35K0 18 10 18631 bound19,
  mkEC 2 okE35K0 19 11 16860 bound20,
  mkEC 2 okE35K0 20 12 14283 bound21,
  mkEC 2 okE35K0 21 13 11472 bound22,
  mkEC 2 okE35K0 22 14 8771 bound23,
  mkEC 2 okE35K0 23 15 6390 bound24,
  mkEC 2 okE35K0 24 16 4445 bound25,
  mkEC 2 okE35K0 25 17 2963 bound26,
  mkEC 2 okE35K1 26 0 1894 bound27,
  mkEC 2 okE35K1 27 1 1162 bound28]
open ShareR36K0N28 in
private def r36_0 : List SharedCharge := [
  mkEC 0 okE36K0 10 0 4 bound11,
  mkEC 0 okE36K0 11 1 19 bound12,
  mkEC 0 okE36K0 12 2 69 bound13,
  mkEC 0 okE36K0 13 3 179 bound14,
  mkEC 0 okE36K0 14 4 355 bound15,
  mkEC 0 okE36K0 15 5 565 bound16,
  mkEC 0 okE36K0 16 6 751 bound17,
  mkEC 0 okE36K0 17 7 856 bound18,
  mkEC 0 okE36K0 18 8 856 bound19,
  mkEC 0 okE36K0 19 9 794 bound20,
  mkEC 0 okE36K0 20 10 694 bound21,
  mkEC 0 okE36K0 21 11 570 bound22,
  mkEC 0 okE36K0 22 12 445 bound23,
  mkEC 0 okE36K0 23 13 332 bound24,
  mkEC 0 okE36K0 24 14 236 bound25,
  mkEC 0 okE36K0 25 15 161 bound26,
  mkEC 0 okE36K0 26 16 105 bound27,
  mkEC 0 okE36K0 27 17 66 bound28]
open ShareR36K1N28 in
private def r36_1 : List SharedCharge := [
  mkEC 1 okE36K0 10 0 2 bound11,
  mkEC 1 okE36K0 11 1 4 bound12,
  mkEC 1 okE36K0 12 2 11 bound13,
  mkEC 1 okE36K0 13 3 30 bound14,
  mkEC 1 okE36K0 14 4 62 bound15,
  mkEC 1 okE36K0 15 5 105 bound16,
  mkEC 1 okE36K0 16 6 149 bound17,
  mkEC 1 okE36K0 17 7 184 bound18,
  mkEC 1 okE36K0 18 8 198 bound19,
  mkEC 1 okE36K0 19 9 198 bound20,
  mkEC 1 okE36K0 20 10 187 bound21,
  mkEC 1 okE36K0 21 11 166 bound22,
  mkEC 1 okE36K0 22 12 141 bound23,
  mkEC 1 okE36K0 23 13 114 bound24,
  mkEC 1 okE36K0 24 14 88 bound25,
  mkEC 1 okE36K0 25 15 65 bound26,
  mkEC 1 okE36K0 26 16 46 bound27,
  mkEC 1 okE36K0 27 17 32 bound28]
open ShareR36K2N28 in
private def r36_2 : List SharedCharge := [
  mkEC 2 okE36K0 10 0 2 bound11,
  mkEC 2 okE36K0 11 1 2 bound12,
  mkEC 2 okE36K0 12 2 2 bound13,
  mkEC 2 okE36K0 13 3 2 bound14,
  mkEC 2 okE36K0 14 4 2 bound15,
  mkEC 2 okE36K0 15 5 3 bound16,
  mkEC 2 okE36K0 16 6 3 bound17,
  mkEC 2 okE36K0 17 7 3 bound18,
  mkEC 2 okE36K0 18 8 4 bound19,
  mkEC 2 okE36K0 19 9 4 bound20,
  mkEC 2 okE36K0 20 10 3 bound21,
  mkEC 2 okE36K0 21 11 3 bound22,
  mkEC 2 okE36K0 22 12 3 bound23,
  mkEC 2 okE36K0 23 13 3 bound24,
  mkEC 2 okE36K0 24 14 2 bound25,
  mkEC 2 okE36K0 25 15 2 bound26,
  mkEC 2 okE36K0 26 16 2 bound27,
  mkEC 2 okE36K0 27 17 2 bound28]
open ShareR37K0N28 in
private def r37_0 : List SharedCharge := [
  mkEC 0 okE37K0 10 0 3 bound11,
  mkEC 0 okE37K0 11 1 11 bound12,
  mkEC 0 okE37K0 12 2 39 bound13,
  mkEC 0 okE37K0 13 3 99 bound14,
  mkEC 0 okE37K0 14 4 196 bound15,
  mkEC 0 okE37K0 15 5 311 bound16,
  mkEC 0 okE37K0 16 6 413 bound17,
  mkEC 0 okE37K0 17 7 471 bound18,
  mkEC 0 okE37K0 18 8 470 bound19,
  mkEC 0 okE37K0 19 9 436 bound20,
  mkEC 0 okE37K0 20 10 381 bound21,
  mkEC 0 okE37K0 21 11 313 bound22,
  mkEC 0 okE37K0 22 12 245 bound23,
  mkEC 0 okE37K0 23 13 182 bound24,
  mkEC 0 okE37K0 24 14 130 bound25,
  mkEC 0 okE37K0 25 15 89 bound26,
  mkEC 0 okE37K0 26 16 58 bound27,
  mkEC 0 okE37K0 27 17 37 bound28]
open ShareR37K1N28 in
private def r37_1 : List SharedCharge := [
  mkEC 1 okE37K0 10 0 2 bound11,
  mkEC 1 okE37K0 11 1 3 bound12,
  mkEC 1 okE37K0 12 2 7 bound13,
  mkEC 1 okE37K0 13 3 17 bound14,
  mkEC 1 okE37K0 14 4 35 bound15,
  mkEC 1 okE37K0 15 5 58 bound16,
  mkEC 1 okE37K0 16 6 83 bound17,
  mkEC 1 okE37K0 17 7 102 bound18,
  mkEC 1 okE37K0 18 8 109 bound19,
  mkEC 1 okE37K0 19 9 109 bound20,
  mkEC 1 okE37K0 20 10 103 bound21,
  mkEC 1 okE37K0 21 11 92 bound22,
  mkEC 1 okE37K0 22 12 78 bound23,
  mkEC 1 okE37K0 23 13 63 bound24,
  mkEC 1 okE37K0 24 14 49 bound25,
  mkEC 1 okE37K0 25 15 36 bound26,
  mkEC 1 okE37K0 26 16 26 bound27,
  mkEC 1 okE37K0 27 17 18 bound28]
open ShareR37K2N28 in
private def r37_2 : List SharedCharge := [
  mkEC 2 okE37K0 10 0 2 bound11,
  mkEC 2 okE37K0 11 1 2 bound12,
  mkEC 2 okE37K0 12 2 2 bound13,
  mkEC 2 okE37K0 13 3 2 bound14,
  mkEC 2 okE37K0 14 4 2 bound15,
  mkEC 2 okE37K0 15 5 2 bound16,
  mkEC 2 okE37K0 16 6 2 bound17,
  mkEC 2 okE37K0 17 7 3 bound18,
  mkEC 2 okE37K0 18 8 3 bound19,
  mkEC 2 okE37K0 19 9 3 bound20,
  mkEC 2 okE37K0 20 10 3 bound21,
  mkEC 2 okE37K0 21 11 2 bound22,
  mkEC 2 okE37K0 22 12 2 bound23,
  mkEC 2 okE37K0 23 13 2 bound24,
  mkEC 2 okE37K0 24 14 2 bound25,
  mkEC 2 okE37K0 25 15 2 bound26,
  mkEC 2 okE37K0 26 16 2 bound27,
  mkEC 2 okE37K0 27 17 2 bound28]
open ShareR38K0N28 in
private def r38_0 : List SharedCharge := [
  mkEC 0 okE38K0 10 0 2 bound11,
  mkEC 0 okE38K0 11 1 4 bound12,
  mkEC 0 okE38K0 12 2 13 bound13,
  mkEC 0 okE38K0 13 3 31 bound14,
  mkEC 0 okE38K0 14 4 60 bound15,
  mkEC 0 okE38K0 15 5 94 bound16,
  mkEC 0 okE38K0 16 6 125 bound17,
  mkEC 0 okE38K0 17 7 142 bound18,
  mkEC 0 okE38K0 18 8 142 bound19,
  mkEC 0 okE38K0 19 9 132 bound20,
  mkEC 0 okE38K0 20 10 115 bound21,
  mkEC 0 okE38K0 21 11 95 bound22,
  mkEC 0 okE38K0 22 12 75 bound23,
  mkEC 0 okE38K0 23 13 56 bound24,
  mkEC 0 okE38K0 24 14 40 bound25,
  mkEC 0 okE38K0 25 15 28 bound26,
  mkEC 0 okE38K0 26 16 19 bound27,
  mkEC 0 okE38K0 27 17 12 bound28]
open ShareR38K1N28 in
private def r38_1 : List SharedCharge := [
  mkEC 1 okE38K0 10 0 2 bound11,
  mkEC 1 okE38K0 11 1 2 bound12,
  mkEC 1 okE38K0 12 2 3 bound13,
  mkEC 1 okE38K0 13 3 6 bound14,
  mkEC 1 okE38K0 14 4 11 bound15,
  mkEC 1 okE38K0 15 5 18 bound16,
  mkEC 1 okE38K0 16 6 26 bound17,
  mkEC 1 okE38K0 17 7 31 bound18,
  mkEC 1 okE38K0 18 8 34 bound19,
  mkEC 1 okE38K0 19 9 34 bound20,
  mkEC 1 okE38K0 20 10 32 bound21,
  mkEC 1 okE38K0 21 11 28 bound22,
  mkEC 1 okE38K0 22 12 24 bound23,
  mkEC 1 okE38K0 23 13 20 bound24,
  mkEC 1 okE38K0 24 14 16 bound25,
  mkEC 1 okE38K0 25 15 12 bound26,
  mkEC 1 okE38K0 26 16 9 bound27,
  mkEC 1 okE38K0 27 17 6 bound28]
open ShareR38K2N28 in
private def r38_2 : List SharedCharge := [
  mkEC 2 okE38K0 10 0 2 bound11,
  mkEC 2 okE38K0 11 1 2 bound12,
  mkEC 2 okE38K0 12 2 2 bound13,
  mkEC 2 okE38K0 13 3 2 bound14,
  mkEC 2 okE38K0 14 4 2 bound15,
  mkEC 2 okE38K0 15 5 2 bound16,
  mkEC 2 okE38K0 16 6 2 bound17,
  mkEC 2 okE38K0 17 7 2 bound18,
  mkEC 2 okE38K0 18 8 2 bound19,
  mkEC 2 okE38K0 19 9 2 bound20,
  mkEC 2 okE38K0 20 10 2 bound21,
  mkEC 2 okE38K0 21 11 2 bound22,
  mkEC 2 okE38K0 22 12 2 bound23,
  mkEC 2 okE38K0 23 13 2 bound24,
  mkEC 2 okE38K0 24 14 2 bound25,
  mkEC 2 okE38K0 25 15 2 bound26,
  mkEC 2 okE38K0 26 16 2 bound27,
  mkEC 2 okE38K0 27 17 2 bound28]
open ShareR39K0N28 in
private def r39_0 : List SharedCharge := [
  mkEC 0 okE39K0 10 0 2 bound11,
  mkEC 0 okE39K0 11 1 2 bound12,
  mkEC 0 okE39K0 12 2 4 bound13,
  mkEC 0 okE39K0 13 3 8 bound14,
  mkEC 0 okE39K0 14 4 15 bound15,
  mkEC 0 okE39K0 15 5 23 bound16,
  mkEC 0 okE39K0 16 6 31 bound17,
  mkEC 0 okE39K0 17 7 35 bound18,
  mkEC 0 okE39K0 18 8 35 bound19,
  mkEC 0 okE39K0 19 9 32 bound20,
  mkEC 0 okE39K0 20 10 28 bound21,
  mkEC 0 okE39K0 21 11 24 bound22,
  mkEC 0 okE39K0 22 12 19 bound23,
  mkEC 0 okE39K0 23 13 14 bound24,
  mkEC 0 okE39K0 24 14 11 bound25,
  mkEC 0 okE39K0 25 15 8 bound26,
  mkEC 0 okE39K0 26 16 6 bound27,
  mkEC 0 okE39K0 27 17 4 bound28]
open ShareR39K1N28 in
private def r39_1 : List SharedCharge := [
  mkEC 1 okE39K0 10 0 2 bound11,
  mkEC 1 okE39K0 11 1 2 bound12,
  mkEC 1 okE39K0 12 2 2 bound13,
  mkEC 1 okE39K0 13 3 3 bound14,
  mkEC 1 okE39K0 14 4 4 bound15,
  mkEC 1 okE39K0 15 5 5 bound16,
  mkEC 1 okE39K0 16 6 7 bound17,
  mkEC 1 okE39K0 17 7 9 bound18,
  mkEC 1 okE39K0 18 8 9 bound19,
  mkEC 1 okE39K0 19 9 9 bound20,
  mkEC 1 okE39K0 20 10 9 bound21,
  mkEC 1 okE39K0 21 11 8 bound22,
  mkEC 1 okE39K0 22 12 7 bound23,
  mkEC 1 okE39K0 23 13 6 bound24,
  mkEC 1 okE39K0 24 14 5 bound25,
  mkEC 1 okE39K0 25 15 4 bound26,
  mkEC 1 okE39K0 26 16 3 bound27,
  mkEC 1 okE39K0 27 17 3 bound28]
open ShareR39K2N28 in
private def r39_2 : List SharedCharge := [
  mkEC 2 okE39K0 10 0 2 bound11,
  mkEC 2 okE39K0 11 1 2 bound12,
  mkEC 2 okE39K0 12 2 2 bound13,
  mkEC 2 okE39K0 13 3 2 bound14,
  mkEC 2 okE39K0 14 4 2 bound15,
  mkEC 2 okE39K0 15 5 2 bound16,
  mkEC 2 okE39K0 16 6 2 bound17,
  mkEC 2 okE39K0 17 7 2 bound18,
  mkEC 2 okE39K0 18 8 2 bound19,
  mkEC 2 okE39K0 19 9 2 bound20,
  mkEC 2 okE39K0 20 10 2 bound21,
  mkEC 2 okE39K0 21 11 2 bound22,
  mkEC 2 okE39K0 22 12 2 bound23,
  mkEC 2 okE39K0 23 13 2 bound24,
  mkEC 2 okE39K0 24 14 2 bound25,
  mkEC 2 okE39K0 25 15 2 bound26,
  mkEC 2 okE39K0 26 16 2 bound27,
  mkEC 2 okE39K0 27 17 2 bound28]

def sharedRows : SharedCharges := fun j k i =>
  match j.val, k.val with
  | 32, 0 => pick 9 i.val r32_0
  | 32, 1 => pick 9 i.val r32_1
  | 32, 2 => pick 9 i.val r32_2
  | 33, 0 => pick 9 i.val r33_0
  | 33, 1 => pick 9 i.val r33_1
  | 33, 2 => pick 9 i.val r33_2
  | 34, 0 => pick 9 i.val r34_0
  | 34, 1 => pick 9 i.val r34_1
  | 34, 2 => pick 9 i.val r34_2
  | 35, 0 => pick 8 i.val r35_0
  | 35, 1 => pick 8 i.val r35_1
  | 35, 2 => pick 8 i.val r35_2
  | 36, 0 => pick 10 i.val r36_0
  | 36, 1 => pick 10 i.val r36_1
  | 36, 2 => pick 10 i.val r36_2
  | 37, 0 => pick 10 i.val r37_0
  | 37, 1 => pick 10 i.val r37_1
  | 37, 2 => pick 10 i.val r37_2
  | 38, 0 => pick 10 i.val r38_0
  | 38, 1 => pick 10 i.val r38_1
  | 38, 2 => pick 10 i.val r38_2
  | 39, 0 => pick 10 i.val r39_0
  | 39, 1 => pick 10 i.val r39_1
  | 39, 2 => pick 10 i.val r39_2
  | _, _ => none

theorem sharedComplete : SharedComplete sharedRows := by decide +kernel

theorem sharedSum : sharedTotal sharedRows = 89609654 := by decide +kernel

theorem weightedProjection : pooled projected ≤ 89609654 := by
  have h := sharedProjection sharedRows sharedComplete
  rw [sharedSum] at h
  exact_mod_cast h

#print axioms weightedProjection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
