import Uniform2752InteriorBandSieveColAll
import Uniform2752InteriorBandSieveSetsIndex

/-! The cover checks of pieces [24, 29, 32, 37, 40, 41]: every entry is found in its column's trees with its profile,
in slices of at most 4000 entries. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Uniform2752InteriorBandSieveSetsData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pk24c0s0 : (sliceE 0 (L24.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk24c0 : (pieceE (pc24, L24) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk24c0s0

theorem pk24c1s0 : (sliceE 1 ((L24.getD 1 []).take 302)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk24c1s1 : (sliceE 1 ((L24.getD 1 []).drop 302)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk24c1 : (pieceE (pc24, L24) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact all_split 1 _ (L24.getD 1 []) 302 pk24c1s0 (pk24c1s1)

theorem pk24c2s0 : (sliceE 2 (L24.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk24c2 : (pieceE (pc24, L24) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk24c2s0

theorem pk24c3s0 : (sliceE 3 (L24.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk24c3 : (pieceE (pc24, L24) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk24c3s0

theorem pk24c4s0 : (sliceE 4 (L24.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk24c4 : (pieceE (pc24, L24) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk24c4s0

theorem pk24c5s0 : (sliceE 5 (L24.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk24c5 : (pieceE (pc24, L24) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk24c5s0

theorem pk24c6s0 : (sliceE 6 (L24.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk24c6 : (pieceE (pc24, L24) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk24c6s0

theorem pk24c7s0 : (sliceE 7 ((L24.getD 7 []).take 300)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk24c7s1 : (sliceE 7 ((L24.getD 7 []).drop 300)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk24c7 : (pieceE (pc24, L24) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact all_split 7 _ (L24.getD 7 []) 300 pk24c7s0 (pk24c7s1)

theorem pk24c8s0 : (sliceE 8 (L24.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk24c8 : (pieceE (pc24, L24) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk24c8s0

theorem pk24c9s0 : (sliceE 9 (L24.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk24c9 : (pieceE (pc24, L24) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk24c9s0

theorem pk24c10s0 : (sliceE 10 (L24.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk24c10 : (pieceE (pc24, L24) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk24c10s0

theorem pk24c11s0 : (sliceE 11 (L24.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk24c11 : (pieceE (pc24, L24) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk24c11s0

theorem pk24c12s0 : (sliceE 12 (L24.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk24c12 : (pieceE (pc24, L24) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk24c12s0

theorem pk24c13s0 : (sliceE 13 (L24.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk24c13 : (pieceE (pc24, L24) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk24c13s0

theorem pk24c14s0 : (sliceE 14 (L24.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk24c14 : (pieceE (pc24, L24) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk24c14s0

theorem pk24c15s0 : (sliceE 15 (L24.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk24c15 : (pieceE (pc24, L24) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk24c15s0

theorem pk24c16s0 : (sliceE 16 (L24.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk24c16 : (pieceE (pc24, L24) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk24c16s0

theorem pk24c17s0 : (sliceE 17 (L24.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk24c17 : (pieceE (pc24, L24) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk24c17s0

theorem pk24c18s0 : (sliceE 18 (L24.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk24c18 : (pieceE (pc24, L24) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk24c18s0

theorem pk24c19s0 : (sliceE 19 (L24.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk24c19 : (pieceE (pc24, L24) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk24c19s0

theorem pk24c20s0 : (sliceE 20 (L24.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk24c20 : (pieceE (pc24, L24) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk24c20s0

theorem pk24 : PieceOK ChOf gP (pc24, L24) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk24c20 (lt_cases _ 19 pk24c19 (lt_cases _ 18 pk24c18 (lt_cases _ 17 pk24c17 (lt_cases _ 16 pk24c16 (lt_cases _ 15 pk24c15 (lt_cases _ 14 pk24c14 (lt_cases _ 13 pk24c13 (lt_cases _ 12 pk24c12 (lt_cases _ 11 pk24c11 (lt_cases _ 10 pk24c10 (lt_cases _ 9 pk24c9 (lt_cases _ 8 pk24c8 (lt_cases _ 7 pk24c7 (lt_cases _ 6 pk24c6 (lt_cases _ 5 pk24c5 (lt_cases _ 4 pk24c4 (lt_cases _ 3 pk24c3 (lt_cases _ 2 pk24c2 (lt_cases _ 1 pk24c1 (lt_cases _ 0 pk24c0 (lt_zero _))))))))))))))))))))))

theorem pk29c0s0 : (sliceE 0 (L29.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk29c0 : (pieceE (pc29, L29) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk29c0s0

theorem pk29c1s0 : (sliceE 1 ((L29.getD 1 []).take 276)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk29c1s1 : (sliceE 1 ((L29.getD 1 []).drop 276)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk29c1 : (pieceE (pc29, L29) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact all_split 1 _ (L29.getD 1 []) 276 pk29c1s0 (pk29c1s1)

theorem pk29c2s0 : (sliceE 2 (L29.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk29c2 : (pieceE (pc29, L29) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk29c2s0

theorem pk29c3s0 : (sliceE 3 (L29.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk29c3 : (pieceE (pc29, L29) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk29c3s0

theorem pk29c4s0 : (sliceE 4 (L29.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk29c4 : (pieceE (pc29, L29) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk29c4s0

theorem pk29c5s0 : (sliceE 5 (L29.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk29c5 : (pieceE (pc29, L29) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk29c5s0

theorem pk29c6s0 : (sliceE 6 (L29.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk29c6 : (pieceE (pc29, L29) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk29c6s0

theorem pk29c7s0 : (sliceE 7 ((L29.getD 7 []).take 279)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk29c7s1 : (sliceE 7 ((L29.getD 7 []).drop 279)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk29c7 : (pieceE (pc29, L29) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact all_split 7 _ (L29.getD 7 []) 279 pk29c7s0 (pk29c7s1)

theorem pk29c8s0 : (sliceE 8 (L29.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk29c8 : (pieceE (pc29, L29) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk29c8s0

theorem pk29c9s0 : (sliceE 9 (L29.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk29c9 : (pieceE (pc29, L29) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk29c9s0

theorem pk29c10s0 : (sliceE 10 (L29.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk29c10 : (pieceE (pc29, L29) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk29c10s0

theorem pk29c11s0 : (sliceE 11 (L29.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk29c11 : (pieceE (pc29, L29) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk29c11s0

theorem pk29c12s0 : (sliceE 12 (L29.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk29c12 : (pieceE (pc29, L29) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk29c12s0

theorem pk29c13s0 : (sliceE 13 (L29.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk29c13 : (pieceE (pc29, L29) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk29c13s0

theorem pk29c14s0 : (sliceE 14 (L29.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk29c14 : (pieceE (pc29, L29) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk29c14s0

theorem pk29c15s0 : (sliceE 15 (L29.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk29c15 : (pieceE (pc29, L29) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk29c15s0

theorem pk29c16s0 : (sliceE 16 (L29.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk29c16 : (pieceE (pc29, L29) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk29c16s0

theorem pk29c17s0 : (sliceE 17 (L29.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk29c17 : (pieceE (pc29, L29) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk29c17s0

theorem pk29c18s0 : (sliceE 18 (L29.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk29c18 : (pieceE (pc29, L29) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk29c18s0

theorem pk29c19s0 : (sliceE 19 (L29.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk29c19 : (pieceE (pc29, L29) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk29c19s0

theorem pk29c20s0 : (sliceE 20 (L29.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk29c20 : (pieceE (pc29, L29) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk29c20s0

theorem pk29 : PieceOK ChOf gP (pc29, L29) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk29c20 (lt_cases _ 19 pk29c19 (lt_cases _ 18 pk29c18 (lt_cases _ 17 pk29c17 (lt_cases _ 16 pk29c16 (lt_cases _ 15 pk29c15 (lt_cases _ 14 pk29c14 (lt_cases _ 13 pk29c13 (lt_cases _ 12 pk29c12 (lt_cases _ 11 pk29c11 (lt_cases _ 10 pk29c10 (lt_cases _ 9 pk29c9 (lt_cases _ 8 pk29c8 (lt_cases _ 7 pk29c7 (lt_cases _ 6 pk29c6 (lt_cases _ 5 pk29c5 (lt_cases _ 4 pk29c4 (lt_cases _ 3 pk29c3 (lt_cases _ 2 pk29c2 (lt_cases _ 1 pk29c1 (lt_cases _ 0 pk29c0 (lt_zero _))))))))))))))))))))))

theorem pk32c0s0 : (sliceE 0 (L32.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk32c0 : (pieceE (pc32, L32) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk32c0s0

theorem pk32c1s0 : (sliceE 1 (L32.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk32c1 : (pieceE (pc32, L32) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk32c1s0

theorem pk32c2s0 : (sliceE 2 (L32.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk32c2 : (pieceE (pc32, L32) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk32c2s0

theorem pk32c3s0 : (sliceE 3 (L32.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk32c3 : (pieceE (pc32, L32) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk32c3s0

theorem pk32c4s0 : (sliceE 4 (L32.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk32c4 : (pieceE (pc32, L32) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk32c4s0

theorem pk32c5s0 : (sliceE 5 (L32.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk32c5 : (pieceE (pc32, L32) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk32c5s0

theorem pk32c6s0 : (sliceE 6 (L32.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk32c6 : (pieceE (pc32, L32) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk32c6s0

theorem pk32c7s0 : (sliceE 7 (L32.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk32c7 : (pieceE (pc32, L32) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk32c7s0

theorem pk32c8s0 : (sliceE 8 (L32.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk32c8 : (pieceE (pc32, L32) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk32c8s0

theorem pk32c9s0 : (sliceE 9 (L32.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk32c9 : (pieceE (pc32, L32) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk32c9s0

theorem pk32c10s0 : (sliceE 10 (L32.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk32c10 : (pieceE (pc32, L32) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk32c10s0

theorem pk32c11s0 : (sliceE 11 (L32.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk32c11 : (pieceE (pc32, L32) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk32c11s0

theorem pk32c12s0 : (sliceE 12 (L32.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk32c12 : (pieceE (pc32, L32) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk32c12s0

theorem pk32c13s0 : (sliceE 13 (L32.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk32c13 : (pieceE (pc32, L32) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk32c13s0

theorem pk32c14s0 : (sliceE 14 (L32.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk32c14 : (pieceE (pc32, L32) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk32c14s0

theorem pk32c15s0 : (sliceE 15 (L32.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk32c15 : (pieceE (pc32, L32) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk32c15s0

theorem pk32c16s0 : (sliceE 16 (L32.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk32c16 : (pieceE (pc32, L32) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk32c16s0

theorem pk32c17s0 : (sliceE 17 (L32.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk32c17 : (pieceE (pc32, L32) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk32c17s0

theorem pk32c18s0 : (sliceE 18 (L32.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk32c18 : (pieceE (pc32, L32) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk32c18s0

theorem pk32c19s0 : (sliceE 19 (L32.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk32c19 : (pieceE (pc32, L32) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk32c19s0

theorem pk32c20s0 : (sliceE 20 (L32.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk32c20 : (pieceE (pc32, L32) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk32c20s0

theorem pk32 : PieceOK ChOf gP (pc32, L32) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk32c20 (lt_cases _ 19 pk32c19 (lt_cases _ 18 pk32c18 (lt_cases _ 17 pk32c17 (lt_cases _ 16 pk32c16 (lt_cases _ 15 pk32c15 (lt_cases _ 14 pk32c14 (lt_cases _ 13 pk32c13 (lt_cases _ 12 pk32c12 (lt_cases _ 11 pk32c11 (lt_cases _ 10 pk32c10 (lt_cases _ 9 pk32c9 (lt_cases _ 8 pk32c8 (lt_cases _ 7 pk32c7 (lt_cases _ 6 pk32c6 (lt_cases _ 5 pk32c5 (lt_cases _ 4 pk32c4 (lt_cases _ 3 pk32c3 (lt_cases _ 2 pk32c2 (lt_cases _ 1 pk32c1 (lt_cases _ 0 pk32c0 (lt_zero _))))))))))))))))))))))

theorem pk37c0s0 : (sliceE 0 (L37.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk37c0 : (pieceE (pc37, L37) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk37c0s0

theorem pk37c1s0 : (sliceE 1 (L37.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk37c1 : (pieceE (pc37, L37) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk37c1s0

theorem pk37c2s0 : (sliceE 2 (L37.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk37c2 : (pieceE (pc37, L37) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk37c2s0

theorem pk37c3s0 : (sliceE 3 (L37.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk37c3 : (pieceE (pc37, L37) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk37c3s0

theorem pk37c4s0 : (sliceE 4 (L37.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk37c4 : (pieceE (pc37, L37) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk37c4s0

theorem pk37c5s0 : (sliceE 5 (L37.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk37c5 : (pieceE (pc37, L37) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk37c5s0

theorem pk37c6s0 : (sliceE 6 (L37.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk37c6 : (pieceE (pc37, L37) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk37c6s0

theorem pk37c7s0 : (sliceE 7 (L37.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk37c7 : (pieceE (pc37, L37) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk37c7s0

theorem pk37c8s0 : (sliceE 8 (L37.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk37c8 : (pieceE (pc37, L37) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk37c8s0

theorem pk37c9s0 : (sliceE 9 (L37.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk37c9 : (pieceE (pc37, L37) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk37c9s0

theorem pk37c10s0 : (sliceE 10 (L37.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk37c10 : (pieceE (pc37, L37) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk37c10s0

theorem pk37c11s0 : (sliceE 11 (L37.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk37c11 : (pieceE (pc37, L37) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk37c11s0

theorem pk37c12s0 : (sliceE 12 (L37.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk37c12 : (pieceE (pc37, L37) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk37c12s0

theorem pk37c13s0 : (sliceE 13 (L37.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk37c13 : (pieceE (pc37, L37) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk37c13s0

theorem pk37c14s0 : (sliceE 14 (L37.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk37c14 : (pieceE (pc37, L37) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk37c14s0

theorem pk37c15s0 : (sliceE 15 (L37.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk37c15 : (pieceE (pc37, L37) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk37c15s0

theorem pk37c16s0 : (sliceE 16 (L37.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk37c16 : (pieceE (pc37, L37) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk37c16s0

theorem pk37c17s0 : (sliceE 17 (L37.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk37c17 : (pieceE (pc37, L37) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk37c17s0

theorem pk37c18s0 : (sliceE 18 (L37.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk37c18 : (pieceE (pc37, L37) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk37c18s0

theorem pk37c19s0 : (sliceE 19 (L37.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk37c19 : (pieceE (pc37, L37) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk37c19s0

theorem pk37c20s0 : (sliceE 20 (L37.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk37c20 : (pieceE (pc37, L37) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk37c20s0

theorem pk37 : PieceOK ChOf gP (pc37, L37) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk37c20 (lt_cases _ 19 pk37c19 (lt_cases _ 18 pk37c18 (lt_cases _ 17 pk37c17 (lt_cases _ 16 pk37c16 (lt_cases _ 15 pk37c15 (lt_cases _ 14 pk37c14 (lt_cases _ 13 pk37c13 (lt_cases _ 12 pk37c12 (lt_cases _ 11 pk37c11 (lt_cases _ 10 pk37c10 (lt_cases _ 9 pk37c9 (lt_cases _ 8 pk37c8 (lt_cases _ 7 pk37c7 (lt_cases _ 6 pk37c6 (lt_cases _ 5 pk37c5 (lt_cases _ 4 pk37c4 (lt_cases _ 3 pk37c3 (lt_cases _ 2 pk37c2 (lt_cases _ 1 pk37c1 (lt_cases _ 0 pk37c0 (lt_zero _))))))))))))))))))))))

theorem pk40c0s0 : (sliceE 0 (L40.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk40c0 : (pieceE (pc40, L40) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk40c0s0

theorem pk40c1s0 : (sliceE 1 (L40.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk40c1 : (pieceE (pc40, L40) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk40c1s0

theorem pk40c2s0 : (sliceE 2 (L40.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk40c2 : (pieceE (pc40, L40) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk40c2s0

theorem pk40c3s0 : (sliceE 3 (L40.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk40c3 : (pieceE (pc40, L40) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk40c3s0

theorem pk40c4s0 : (sliceE 4 (L40.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk40c4 : (pieceE (pc40, L40) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk40c4s0

theorem pk40c5s0 : (sliceE 5 (L40.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk40c5 : (pieceE (pc40, L40) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk40c5s0

theorem pk40c6s0 : (sliceE 6 (L40.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk40c6 : (pieceE (pc40, L40) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk40c6s0

theorem pk40c7s0 : (sliceE 7 (L40.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk40c7 : (pieceE (pc40, L40) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk40c7s0

theorem pk40c8s0 : (sliceE 8 (L40.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk40c8 : (pieceE (pc40, L40) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk40c8s0

theorem pk40c9s0 : (sliceE 9 (L40.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk40c9 : (pieceE (pc40, L40) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk40c9s0

theorem pk40c10s0 : (sliceE 10 (L40.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk40c10 : (pieceE (pc40, L40) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk40c10s0

theorem pk40c11s0 : (sliceE 11 (L40.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk40c11 : (pieceE (pc40, L40) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk40c11s0

theorem pk40c12s0 : (sliceE 12 (L40.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk40c12 : (pieceE (pc40, L40) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk40c12s0

theorem pk40c13s0 : (sliceE 13 (L40.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk40c13 : (pieceE (pc40, L40) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk40c13s0

theorem pk40c14s0 : (sliceE 14 (L40.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk40c14 : (pieceE (pc40, L40) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk40c14s0

theorem pk40c15s0 : (sliceE 15 (L40.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk40c15 : (pieceE (pc40, L40) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk40c15s0

theorem pk40c16s0 : (sliceE 16 (L40.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk40c16 : (pieceE (pc40, L40) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk40c16s0

theorem pk40c17s0 : (sliceE 17 (L40.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk40c17 : (pieceE (pc40, L40) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk40c17s0

theorem pk40c18s0 : (sliceE 18 (L40.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk40c18 : (pieceE (pc40, L40) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk40c18s0

theorem pk40c19s0 : (sliceE 19 (L40.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk40c19 : (pieceE (pc40, L40) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk40c19s0

theorem pk40c20s0 : (sliceE 20 (L40.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk40c20 : (pieceE (pc40, L40) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk40c20s0

theorem pk40 : PieceOK ChOf gP (pc40, L40) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk40c20 (lt_cases _ 19 pk40c19 (lt_cases _ 18 pk40c18 (lt_cases _ 17 pk40c17 (lt_cases _ 16 pk40c16 (lt_cases _ 15 pk40c15 (lt_cases _ 14 pk40c14 (lt_cases _ 13 pk40c13 (lt_cases _ 12 pk40c12 (lt_cases _ 11 pk40c11 (lt_cases _ 10 pk40c10 (lt_cases _ 9 pk40c9 (lt_cases _ 8 pk40c8 (lt_cases _ 7 pk40c7 (lt_cases _ 6 pk40c6 (lt_cases _ 5 pk40c5 (lt_cases _ 4 pk40c4 (lt_cases _ 3 pk40c3 (lt_cases _ 2 pk40c2 (lt_cases _ 1 pk40c1 (lt_cases _ 0 pk40c0 (lt_zero _))))))))))))))))))))))

theorem pk41c0s0 : (sliceE 0 (L41.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk41c0 : (pieceE (pc41, L41) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk41c0s0

theorem pk41c1s0 : (sliceE 1 (L41.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk41c1 : (pieceE (pc41, L41) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk41c1s0

theorem pk41c2s0 : (sliceE 2 (L41.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk41c2 : (pieceE (pc41, L41) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk41c2s0

theorem pk41c3s0 : (sliceE 3 (L41.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk41c3 : (pieceE (pc41, L41) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk41c3s0

theorem pk41c4s0 : (sliceE 4 (L41.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk41c4 : (pieceE (pc41, L41) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk41c4s0

theorem pk41c5s0 : (sliceE 5 (L41.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk41c5 : (pieceE (pc41, L41) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk41c5s0

theorem pk41c6s0 : (sliceE 6 (L41.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk41c6 : (pieceE (pc41, L41) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk41c6s0

theorem pk41c7s0 : (sliceE 7 (L41.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk41c7 : (pieceE (pc41, L41) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk41c7s0

theorem pk41c8s0 : (sliceE 8 (L41.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk41c8 : (pieceE (pc41, L41) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk41c8s0

theorem pk41c9s0 : (sliceE 9 (L41.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk41c9 : (pieceE (pc41, L41) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk41c9s0

theorem pk41c10s0 : (sliceE 10 (L41.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk41c10 : (pieceE (pc41, L41) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk41c10s0

theorem pk41c11s0 : (sliceE 11 (L41.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk41c11 : (pieceE (pc41, L41) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk41c11s0

theorem pk41c12s0 : (sliceE 12 (L41.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk41c12 : (pieceE (pc41, L41) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk41c12s0

theorem pk41c13s0 : (sliceE 13 (L41.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk41c13 : (pieceE (pc41, L41) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk41c13s0

theorem pk41c14s0 : (sliceE 14 (L41.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk41c14 : (pieceE (pc41, L41) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk41c14s0

theorem pk41c15s0 : (sliceE 15 (L41.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk41c15 : (pieceE (pc41, L41) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk41c15s0

theorem pk41c16s0 : (sliceE 16 (L41.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk41c16 : (pieceE (pc41, L41) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk41c16s0

theorem pk41c17s0 : (sliceE 17 (L41.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk41c17 : (pieceE (pc41, L41) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk41c17s0

theorem pk41c18s0 : (sliceE 18 (L41.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk41c18 : (pieceE (pc41, L41) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk41c18s0

theorem pk41c19s0 : (sliceE 19 (L41.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk41c19 : (pieceE (pc41, L41) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk41c19s0

theorem pk41c20s0 : (sliceE 20 (L41.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk41c20 : (pieceE (pc41, L41) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk41c20s0

theorem pk41 : PieceOK ChOf gP (pc41, L41) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk41c20 (lt_cases _ 19 pk41c19 (lt_cases _ 18 pk41c18 (lt_cases _ 17 pk41c17 (lt_cases _ 16 pk41c16 (lt_cases _ 15 pk41c15 (lt_cases _ 14 pk41c14 (lt_cases _ 13 pk41c13 (lt_cases _ 12 pk41c12 (lt_cases _ 11 pk41c11 (lt_cases _ 10 pk41c10 (lt_cases _ 9 pk41c9 (lt_cases _ 8 pk41c8 (lt_cases _ 7 pk41c7 (lt_cases _ 6 pk41c6 (lt_cases _ 5 pk41c5 (lt_cases _ 4 pk41c4 (lt_cases _ 3 pk41c3 (lt_cases _ 2 pk41c2 (lt_cases _ 1 pk41c1 (lt_cases _ 0 pk41c0 (lt_zero _))))))))))))))))))))))

end Uniform2752InteriorBandSieveColData
