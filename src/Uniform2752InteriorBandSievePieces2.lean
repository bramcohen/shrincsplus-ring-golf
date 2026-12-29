import Uniform2752InteriorBandSieveColAll
import Uniform2752InteriorBandSieveSetsIndex

/-! The cover checks of pieces [1, 14, 16, 30, 35, 39]: every entry is found in its column's trees with its profile,
in slices of at most 4000 entries. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Uniform2752InteriorBandSieveSetsData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pk1c0s0 : (sliceE 0 (L1.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk1c0 : (pieceE (pc1, L1) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk1c0s0

theorem pk1c1s0 : (sliceE 1 (L1.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk1c1 : (pieceE (pc1, L1) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk1c1s0

theorem pk1c2s0 : (sliceE 2 (L1.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk1c2 : (pieceE (pc1, L1) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk1c2s0

theorem pk1c3s0 : (sliceE 3 (L1.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk1c3 : (pieceE (pc1, L1) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk1c3s0

theorem pk1c4s0 : (sliceE 4 (L1.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk1c4 : (pieceE (pc1, L1) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk1c4s0

theorem pk1c5s0 : (sliceE 5 (L1.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk1c5 : (pieceE (pc1, L1) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk1c5s0

theorem pk1c6s0 : (sliceE 6 (L1.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk1c6 : (pieceE (pc1, L1) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk1c6s0

theorem pk1c7s0 : (sliceE 7 (L1.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk1c7 : (pieceE (pc1, L1) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk1c7s0

theorem pk1c8s0 : (sliceE 8 (L1.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk1c8 : (pieceE (pc1, L1) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk1c8s0

theorem pk1c9s0 : (sliceE 9 (L1.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk1c9 : (pieceE (pc1, L1) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk1c9s0

theorem pk1c10s0 : (sliceE 10 (L1.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk1c10 : (pieceE (pc1, L1) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk1c10s0

theorem pk1c11s0 : (sliceE 11 (L1.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk1c11 : (pieceE (pc1, L1) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk1c11s0

theorem pk1c12s0 : (sliceE 12 (L1.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk1c12 : (pieceE (pc1, L1) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk1c12s0

theorem pk1c13s0 : (sliceE 13 (L1.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk1c13 : (pieceE (pc1, L1) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk1c13s0

theorem pk1c14s0 : (sliceE 14 (L1.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk1c14 : (pieceE (pc1, L1) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk1c14s0

theorem pk1c15s0 : (sliceE 15 (L1.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk1c15 : (pieceE (pc1, L1) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk1c15s0

theorem pk1c16s0 : (sliceE 16 (L1.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk1c16 : (pieceE (pc1, L1) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk1c16s0

theorem pk1c17s0 : (sliceE 17 (L1.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk1c17 : (pieceE (pc1, L1) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk1c17s0

theorem pk1c18s0 : (sliceE 18 (L1.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk1c18 : (pieceE (pc1, L1) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk1c18s0

theorem pk1c19s0 : (sliceE 19 (L1.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk1c19 : (pieceE (pc1, L1) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk1c19s0

theorem pk1c20s0 : (sliceE 20 (L1.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk1c20 : (pieceE (pc1, L1) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk1c20s0

theorem pk1 : PieceOK ChOf gP (pc1, L1) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk1c20 (lt_cases _ 19 pk1c19 (lt_cases _ 18 pk1c18 (lt_cases _ 17 pk1c17 (lt_cases _ 16 pk1c16 (lt_cases _ 15 pk1c15 (lt_cases _ 14 pk1c14 (lt_cases _ 13 pk1c13 (lt_cases _ 12 pk1c12 (lt_cases _ 11 pk1c11 (lt_cases _ 10 pk1c10 (lt_cases _ 9 pk1c9 (lt_cases _ 8 pk1c8 (lt_cases _ 7 pk1c7 (lt_cases _ 6 pk1c6 (lt_cases _ 5 pk1c5 (lt_cases _ 4 pk1c4 (lt_cases _ 3 pk1c3 (lt_cases _ 2 pk1c2 (lt_cases _ 1 pk1c1 (lt_cases _ 0 pk1c0 (lt_zero _))))))))))))))))))))))

theorem pk14c0s0 : (sliceE 0 ((L14.getD 0 []).take 575)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk14c0s1 : (sliceE 0 ((L14.getD 0 []).drop 575)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk14c0 : (pieceE (pc14, L14) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact all_split 0 _ (L14.getD 0 []) 575 pk14c0s0 (pk14c0s1)

theorem pk14c1s0 : (sliceE 1 (L14.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk14c1 : (pieceE (pc14, L14) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk14c1s0

theorem pk14c2s0 : (sliceE 2 (L14.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk14c2 : (pieceE (pc14, L14) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk14c2s0

theorem pk14c3s0 : (sliceE 3 (L14.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk14c3 : (pieceE (pc14, L14) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk14c3s0

theorem pk14c4s0 : (sliceE 4 (L14.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk14c4 : (pieceE (pc14, L14) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk14c4s0

theorem pk14c5s0 : (sliceE 5 (L14.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk14c5 : (pieceE (pc14, L14) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk14c5s0

theorem pk14c6s0 : (sliceE 6 (L14.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk14c6 : (pieceE (pc14, L14) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk14c6s0

theorem pk14c7s0 : (sliceE 7 (L14.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk14c7 : (pieceE (pc14, L14) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk14c7s0

theorem pk14c8s0 : (sliceE 8 (L14.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk14c8 : (pieceE (pc14, L14) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk14c8s0

theorem pk14c9s0 : (sliceE 9 (L14.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk14c9 : (pieceE (pc14, L14) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk14c9s0

theorem pk14c10s0 : (sliceE 10 (L14.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk14c10 : (pieceE (pc14, L14) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk14c10s0

theorem pk14c11s0 : (sliceE 11 (L14.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk14c11 : (pieceE (pc14, L14) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk14c11s0

theorem pk14c12s0 : (sliceE 12 (L14.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk14c12 : (pieceE (pc14, L14) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk14c12s0

theorem pk14c13s0 : (sliceE 13 (L14.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk14c13 : (pieceE (pc14, L14) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk14c13s0

theorem pk14c14s0 : (sliceE 14 (L14.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk14c14 : (pieceE (pc14, L14) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk14c14s0

theorem pk14c15s0 : (sliceE 15 (L14.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk14c15 : (pieceE (pc14, L14) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk14c15s0

theorem pk14c16s0 : (sliceE 16 (L14.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk14c16 : (pieceE (pc14, L14) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk14c16s0

theorem pk14c17s0 : (sliceE 17 (L14.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk14c17 : (pieceE (pc14, L14) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk14c17s0

theorem pk14c18s0 : (sliceE 18 (L14.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk14c18 : (pieceE (pc14, L14) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk14c18s0

theorem pk14c19s0 : (sliceE 19 (L14.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk14c19 : (pieceE (pc14, L14) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk14c19s0

theorem pk14c20s0 : (sliceE 20 (L14.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk14c20 : (pieceE (pc14, L14) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk14c20s0

theorem pk14 : PieceOK ChOf gP (pc14, L14) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk14c20 (lt_cases _ 19 pk14c19 (lt_cases _ 18 pk14c18 (lt_cases _ 17 pk14c17 (lt_cases _ 16 pk14c16 (lt_cases _ 15 pk14c15 (lt_cases _ 14 pk14c14 (lt_cases _ 13 pk14c13 (lt_cases _ 12 pk14c12 (lt_cases _ 11 pk14c11 (lt_cases _ 10 pk14c10 (lt_cases _ 9 pk14c9 (lt_cases _ 8 pk14c8 (lt_cases _ 7 pk14c7 (lt_cases _ 6 pk14c6 (lt_cases _ 5 pk14c5 (lt_cases _ 4 pk14c4 (lt_cases _ 3 pk14c3 (lt_cases _ 2 pk14c2 (lt_cases _ 1 pk14c1 (lt_cases _ 0 pk14c0 (lt_zero _))))))))))))))))))))))

theorem pk16c0s0 : (sliceE 0 ((L16.getD 0 []).take 276)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk16c0s1 : (sliceE 0 (((L16.getD 0 []).drop 276).take 280)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk16c0s2 : (sliceE 0 (((L16.getD 0 []).drop 276).drop 280)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk16c0 : (pieceE (pc16, L16) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact all_split 0 _ (L16.getD 0 []) 276 pk16c0s0 (all_split 0 _ ((L16.getD 0 []).drop 276) 280 pk16c0s1 (pk16c0s2))

theorem pk16c1s0 : (sliceE 1 (L16.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk16c1 : (pieceE (pc16, L16) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk16c1s0

theorem pk16c2s0 : (sliceE 2 (L16.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk16c2 : (pieceE (pc16, L16) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk16c2s0

theorem pk16c3s0 : (sliceE 3 (L16.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk16c3 : (pieceE (pc16, L16) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk16c3s0

theorem pk16c4s0 : (sliceE 4 (L16.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk16c4 : (pieceE (pc16, L16) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk16c4s0

theorem pk16c5s0 : (sliceE 5 (L16.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk16c5 : (pieceE (pc16, L16) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk16c5s0

theorem pk16c6s0 : (sliceE 6 (L16.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk16c6 : (pieceE (pc16, L16) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk16c6s0

theorem pk16c7s0 : (sliceE 7 (L16.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk16c7 : (pieceE (pc16, L16) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk16c7s0

theorem pk16c8s0 : (sliceE 8 (L16.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk16c8 : (pieceE (pc16, L16) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk16c8s0

theorem pk16c9s0 : (sliceE 9 (L16.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk16c9 : (pieceE (pc16, L16) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk16c9s0

theorem pk16c10s0 : (sliceE 10 (L16.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk16c10 : (pieceE (pc16, L16) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk16c10s0

theorem pk16c11s0 : (sliceE 11 (L16.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk16c11 : (pieceE (pc16, L16) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk16c11s0

theorem pk16c12s0 : (sliceE 12 (L16.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk16c12 : (pieceE (pc16, L16) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk16c12s0

theorem pk16c13s0 : (sliceE 13 (L16.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk16c13 : (pieceE (pc16, L16) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk16c13s0

theorem pk16c14s0 : (sliceE 14 (L16.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk16c14 : (pieceE (pc16, L16) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk16c14s0

theorem pk16c15s0 : (sliceE 15 (L16.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk16c15 : (pieceE (pc16, L16) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk16c15s0

theorem pk16c16s0 : (sliceE 16 (L16.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk16c16 : (pieceE (pc16, L16) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk16c16s0

theorem pk16c17s0 : (sliceE 17 (L16.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk16c17 : (pieceE (pc16, L16) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk16c17s0

theorem pk16c18s0 : (sliceE 18 (L16.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk16c18 : (pieceE (pc16, L16) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk16c18s0

theorem pk16c19s0 : (sliceE 19 (L16.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk16c19 : (pieceE (pc16, L16) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk16c19s0

theorem pk16c20s0 : (sliceE 20 (L16.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk16c20 : (pieceE (pc16, L16) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk16c20s0

theorem pk16 : PieceOK ChOf gP (pc16, L16) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk16c20 (lt_cases _ 19 pk16c19 (lt_cases _ 18 pk16c18 (lt_cases _ 17 pk16c17 (lt_cases _ 16 pk16c16 (lt_cases _ 15 pk16c15 (lt_cases _ 14 pk16c14 (lt_cases _ 13 pk16c13 (lt_cases _ 12 pk16c12 (lt_cases _ 11 pk16c11 (lt_cases _ 10 pk16c10 (lt_cases _ 9 pk16c9 (lt_cases _ 8 pk16c8 (lt_cases _ 7 pk16c7 (lt_cases _ 6 pk16c6 (lt_cases _ 5 pk16c5 (lt_cases _ 4 pk16c4 (lt_cases _ 3 pk16c3 (lt_cases _ 2 pk16c2 (lt_cases _ 1 pk16c1 (lt_cases _ 0 pk16c0 (lt_zero _))))))))))))))))))))))

theorem pk30c0s0 : (sliceE 0 (L30.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk30c0 : (pieceE (pc30, L30) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk30c0s0

theorem pk30c1s0 : (sliceE 1 ((L30.getD 1 []).take 347)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk30c1s1 : (sliceE 1 ((L30.getD 1 []).drop 347)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk30c1 : (pieceE (pc30, L30) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact all_split 1 _ (L30.getD 1 []) 347 pk30c1s0 (pk30c1s1)

theorem pk30c2s0 : (sliceE 2 (L30.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk30c2 : (pieceE (pc30, L30) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk30c2s0

theorem pk30c3s0 : (sliceE 3 (L30.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk30c3 : (pieceE (pc30, L30) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk30c3s0

theorem pk30c4s0 : (sliceE 4 (L30.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk30c4 : (pieceE (pc30, L30) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk30c4s0

theorem pk30c5s0 : (sliceE 5 (L30.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk30c5 : (pieceE (pc30, L30) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk30c5s0

theorem pk30c6s0 : (sliceE 6 (L30.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk30c6 : (pieceE (pc30, L30) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk30c6s0

theorem pk30c7s0 : (sliceE 7 (L30.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk30c7 : (pieceE (pc30, L30) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk30c7s0

theorem pk30c8s0 : (sliceE 8 (L30.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk30c8 : (pieceE (pc30, L30) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk30c8s0

theorem pk30c9s0 : (sliceE 9 (L30.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk30c9 : (pieceE (pc30, L30) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk30c9s0

theorem pk30c10s0 : (sliceE 10 (L30.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk30c10 : (pieceE (pc30, L30) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk30c10s0

theorem pk30c11s0 : (sliceE 11 (L30.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk30c11 : (pieceE (pc30, L30) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk30c11s0

theorem pk30c12s0 : (sliceE 12 (L30.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk30c12 : (pieceE (pc30, L30) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk30c12s0

theorem pk30c13s0 : (sliceE 13 (L30.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk30c13 : (pieceE (pc30, L30) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk30c13s0

theorem pk30c14s0 : (sliceE 14 (L30.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk30c14 : (pieceE (pc30, L30) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk30c14s0

theorem pk30c15s0 : (sliceE 15 (L30.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk30c15 : (pieceE (pc30, L30) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk30c15s0

theorem pk30c16s0 : (sliceE 16 (L30.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk30c16 : (pieceE (pc30, L30) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk30c16s0

theorem pk30c17s0 : (sliceE 17 (L30.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk30c17 : (pieceE (pc30, L30) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk30c17s0

theorem pk30c18s0 : (sliceE 18 (L30.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk30c18 : (pieceE (pc30, L30) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk30c18s0

theorem pk30c19s0 : (sliceE 19 (L30.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk30c19 : (pieceE (pc30, L30) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk30c19s0

theorem pk30c20s0 : (sliceE 20 (L30.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk30c20 : (pieceE (pc30, L30) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk30c20s0

theorem pk30 : PieceOK ChOf gP (pc30, L30) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk30c20 (lt_cases _ 19 pk30c19 (lt_cases _ 18 pk30c18 (lt_cases _ 17 pk30c17 (lt_cases _ 16 pk30c16 (lt_cases _ 15 pk30c15 (lt_cases _ 14 pk30c14 (lt_cases _ 13 pk30c13 (lt_cases _ 12 pk30c12 (lt_cases _ 11 pk30c11 (lt_cases _ 10 pk30c10 (lt_cases _ 9 pk30c9 (lt_cases _ 8 pk30c8 (lt_cases _ 7 pk30c7 (lt_cases _ 6 pk30c6 (lt_cases _ 5 pk30c5 (lt_cases _ 4 pk30c4 (lt_cases _ 3 pk30c3 (lt_cases _ 2 pk30c2 (lt_cases _ 1 pk30c1 (lt_cases _ 0 pk30c0 (lt_zero _))))))))))))))))))))))

theorem pk35c0s0 : (sliceE 0 (L35.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk35c0 : (pieceE (pc35, L35) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk35c0s0

theorem pk35c1s0 : (sliceE 1 (L35.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk35c1 : (pieceE (pc35, L35) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk35c1s0

theorem pk35c2s0 : (sliceE 2 (L35.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk35c2 : (pieceE (pc35, L35) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk35c2s0

theorem pk35c3s0 : (sliceE 3 (L35.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk35c3 : (pieceE (pc35, L35) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk35c3s0

theorem pk35c4s0 : (sliceE 4 (L35.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk35c4 : (pieceE (pc35, L35) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk35c4s0

theorem pk35c5s0 : (sliceE 5 (L35.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk35c5 : (pieceE (pc35, L35) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk35c5s0

theorem pk35c6s0 : (sliceE 6 (L35.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk35c6 : (pieceE (pc35, L35) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk35c6s0

theorem pk35c7s0 : (sliceE 7 (L35.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk35c7 : (pieceE (pc35, L35) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk35c7s0

theorem pk35c8s0 : (sliceE 8 (L35.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk35c8 : (pieceE (pc35, L35) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk35c8s0

theorem pk35c9s0 : (sliceE 9 (L35.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk35c9 : (pieceE (pc35, L35) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk35c9s0

theorem pk35c10s0 : (sliceE 10 (L35.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk35c10 : (pieceE (pc35, L35) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk35c10s0

theorem pk35c11s0 : (sliceE 11 (L35.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk35c11 : (pieceE (pc35, L35) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk35c11s0

theorem pk35c12s0 : (sliceE 12 (L35.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk35c12 : (pieceE (pc35, L35) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk35c12s0

theorem pk35c13s0 : (sliceE 13 (L35.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk35c13 : (pieceE (pc35, L35) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk35c13s0

theorem pk35c14s0 : (sliceE 14 (L35.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk35c14 : (pieceE (pc35, L35) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk35c14s0

theorem pk35c15s0 : (sliceE 15 (L35.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk35c15 : (pieceE (pc35, L35) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk35c15s0

theorem pk35c16s0 : (sliceE 16 (L35.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk35c16 : (pieceE (pc35, L35) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk35c16s0

theorem pk35c17s0 : (sliceE 17 (L35.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk35c17 : (pieceE (pc35, L35) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk35c17s0

theorem pk35c18s0 : (sliceE 18 (L35.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk35c18 : (pieceE (pc35, L35) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk35c18s0

theorem pk35c19s0 : (sliceE 19 (L35.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk35c19 : (pieceE (pc35, L35) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk35c19s0

theorem pk35c20s0 : (sliceE 20 (L35.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk35c20 : (pieceE (pc35, L35) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk35c20s0

theorem pk35 : PieceOK ChOf gP (pc35, L35) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk35c20 (lt_cases _ 19 pk35c19 (lt_cases _ 18 pk35c18 (lt_cases _ 17 pk35c17 (lt_cases _ 16 pk35c16 (lt_cases _ 15 pk35c15 (lt_cases _ 14 pk35c14 (lt_cases _ 13 pk35c13 (lt_cases _ 12 pk35c12 (lt_cases _ 11 pk35c11 (lt_cases _ 10 pk35c10 (lt_cases _ 9 pk35c9 (lt_cases _ 8 pk35c8 (lt_cases _ 7 pk35c7 (lt_cases _ 6 pk35c6 (lt_cases _ 5 pk35c5 (lt_cases _ 4 pk35c4 (lt_cases _ 3 pk35c3 (lt_cases _ 2 pk35c2 (lt_cases _ 1 pk35c1 (lt_cases _ 0 pk35c0 (lt_zero _))))))))))))))))))))))

theorem pk39c0s0 : (sliceE 0 (L39.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk39c0 : (pieceE (pc39, L39) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk39c0s0

theorem pk39c1s0 : (sliceE 1 (L39.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk39c1 : (pieceE (pc39, L39) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk39c1s0

theorem pk39c2s0 : (sliceE 2 (L39.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk39c2 : (pieceE (pc39, L39) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk39c2s0

theorem pk39c3s0 : (sliceE 3 (L39.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk39c3 : (pieceE (pc39, L39) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk39c3s0

theorem pk39c4s0 : (sliceE 4 (L39.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk39c4 : (pieceE (pc39, L39) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk39c4s0

theorem pk39c5s0 : (sliceE 5 (L39.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk39c5 : (pieceE (pc39, L39) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk39c5s0

theorem pk39c6s0 : (sliceE 6 (L39.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk39c6 : (pieceE (pc39, L39) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk39c6s0

theorem pk39c7s0 : (sliceE 7 (L39.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk39c7 : (pieceE (pc39, L39) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk39c7s0

theorem pk39c8s0 : (sliceE 8 (L39.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk39c8 : (pieceE (pc39, L39) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk39c8s0

theorem pk39c9s0 : (sliceE 9 (L39.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk39c9 : (pieceE (pc39, L39) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk39c9s0

theorem pk39c10s0 : (sliceE 10 (L39.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk39c10 : (pieceE (pc39, L39) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk39c10s0

theorem pk39c11s0 : (sliceE 11 (L39.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk39c11 : (pieceE (pc39, L39) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk39c11s0

theorem pk39c12s0 : (sliceE 12 (L39.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk39c12 : (pieceE (pc39, L39) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk39c12s0

theorem pk39c13s0 : (sliceE 13 (L39.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk39c13 : (pieceE (pc39, L39) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk39c13s0

theorem pk39c14s0 : (sliceE 14 (L39.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk39c14 : (pieceE (pc39, L39) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk39c14s0

theorem pk39c15s0 : (sliceE 15 (L39.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk39c15 : (pieceE (pc39, L39) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk39c15s0

theorem pk39c16s0 : (sliceE 16 (L39.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk39c16 : (pieceE (pc39, L39) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk39c16s0

theorem pk39c17s0 : (sliceE 17 (L39.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk39c17 : (pieceE (pc39, L39) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk39c17s0

theorem pk39c18s0 : (sliceE 18 (L39.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk39c18 : (pieceE (pc39, L39) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk39c18s0

theorem pk39c19s0 : (sliceE 19 (L39.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk39c19 : (pieceE (pc39, L39) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk39c19s0

theorem pk39c20s0 : (sliceE 20 (L39.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk39c20 : (pieceE (pc39, L39) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk39c20s0

theorem pk39 : PieceOK ChOf gP (pc39, L39) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk39c20 (lt_cases _ 19 pk39c19 (lt_cases _ 18 pk39c18 (lt_cases _ 17 pk39c17 (lt_cases _ 16 pk39c16 (lt_cases _ 15 pk39c15 (lt_cases _ 14 pk39c14 (lt_cases _ 13 pk39c13 (lt_cases _ 12 pk39c12 (lt_cases _ 11 pk39c11 (lt_cases _ 10 pk39c10 (lt_cases _ 9 pk39c9 (lt_cases _ 8 pk39c8 (lt_cases _ 7 pk39c7 (lt_cases _ 6 pk39c6 (lt_cases _ 5 pk39c5 (lt_cases _ 4 pk39c4 (lt_cases _ 3 pk39c3 (lt_cases _ 2 pk39c2 (lt_cases _ 1 pk39c1 (lt_cases _ 0 pk39c0 (lt_zero _))))))))))))))))))))))

end Uniform2752InteriorBandSieveColData
