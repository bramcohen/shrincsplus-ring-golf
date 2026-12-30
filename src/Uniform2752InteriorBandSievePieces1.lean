import Uniform2752InteriorBandSieveColAll
import Uniform2752InteriorBandSieveSetsIndex

/-! The cover checks of pieces [3, 7, 12, 23, 28]: every entry is found in its column's trees with its profile,
in slices of at most 4000 entries. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Uniform2752InteriorBandSieveSetsData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pk3c0s0 : (sliceE 0 (L3.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk3c0 : (pieceE (pc3, L3) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk3c0s0

theorem pk3c1s0 : (sliceE 1 (L3.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk3c1 : (pieceE (pc3, L3) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk3c1s0

theorem pk3c2s0 : (sliceE 2 (L3.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk3c2 : (pieceE (pc3, L3) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk3c2s0

theorem pk3c3s0 : (sliceE 3 (L3.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk3c3 : (pieceE (pc3, L3) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk3c3s0

theorem pk3c4s0 : (sliceE 4 (L3.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk3c4 : (pieceE (pc3, L3) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk3c4s0

theorem pk3c5s0 : (sliceE 5 (L3.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk3c5 : (pieceE (pc3, L3) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk3c5s0

theorem pk3c6s0 : (sliceE 6 (L3.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk3c6 : (pieceE (pc3, L3) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk3c6s0

theorem pk3c7s0 : (sliceE 7 (L3.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk3c7 : (pieceE (pc3, L3) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk3c7s0

theorem pk3c8s0 : (sliceE 8 (L3.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk3c8 : (pieceE (pc3, L3) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk3c8s0

theorem pk3c9s0 : (sliceE 9 (L3.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk3c9 : (pieceE (pc3, L3) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk3c9s0

theorem pk3c10s0 : (sliceE 10 (L3.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk3c10 : (pieceE (pc3, L3) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk3c10s0

theorem pk3c11s0 : (sliceE 11 (L3.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk3c11 : (pieceE (pc3, L3) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk3c11s0

theorem pk3c12s0 : (sliceE 12 (L3.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk3c12 : (pieceE (pc3, L3) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk3c12s0

theorem pk3c13s0 : (sliceE 13 (L3.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk3c13 : (pieceE (pc3, L3) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk3c13s0

theorem pk3c14s0 : (sliceE 14 (L3.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk3c14 : (pieceE (pc3, L3) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk3c14s0

theorem pk3c15s0 : (sliceE 15 (L3.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk3c15 : (pieceE (pc3, L3) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk3c15s0

theorem pk3c16s0 : (sliceE 16 (L3.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk3c16 : (pieceE (pc3, L3) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk3c16s0

theorem pk3c17s0 : (sliceE 17 (L3.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk3c17 : (pieceE (pc3, L3) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk3c17s0

theorem pk3c18s0 : (sliceE 18 (L3.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk3c18 : (pieceE (pc3, L3) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk3c18s0

theorem pk3c19s0 : (sliceE 19 (L3.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk3c19 : (pieceE (pc3, L3) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk3c19s0

theorem pk3c20s0 : (sliceE 20 (L3.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk3c20 : (pieceE (pc3, L3) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk3c20s0

theorem pk3 : PieceOK ChOf gP (pc3, L3) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk3c20 (lt_cases _ 19 pk3c19 (lt_cases _ 18 pk3c18 (lt_cases _ 17 pk3c17 (lt_cases _ 16 pk3c16 (lt_cases _ 15 pk3c15 (lt_cases _ 14 pk3c14 (lt_cases _ 13 pk3c13 (lt_cases _ 12 pk3c12 (lt_cases _ 11 pk3c11 (lt_cases _ 10 pk3c10 (lt_cases _ 9 pk3c9 (lt_cases _ 8 pk3c8 (lt_cases _ 7 pk3c7 (lt_cases _ 6 pk3c6 (lt_cases _ 5 pk3c5 (lt_cases _ 4 pk3c4 (lt_cases _ 3 pk3c3 (lt_cases _ 2 pk3c2 (lt_cases _ 1 pk3c1 (lt_cases _ 0 pk3c0 (lt_zero _))))))))))))))))))))))

theorem pk7c0s0 : (sliceE 0 (L7.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk7c0 : (pieceE (pc7, L7) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk7c0s0

theorem pk7c1s0 : (sliceE 1 ((L7.getD 1 []).take 549)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk7c1s1 : (sliceE 1 ((L7.getD 1 []).drop 549)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk7c1 : (pieceE (pc7, L7) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact all_split 1 _ (L7.getD 1 []) 549 pk7c1s0 (pk7c1s1)

theorem pk7c2s0 : (sliceE 2 (L7.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk7c2 : (pieceE (pc7, L7) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk7c2s0

theorem pk7c3s0 : (sliceE 3 (L7.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk7c3 : (pieceE (pc7, L7) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk7c3s0

theorem pk7c4s0 : (sliceE 4 (L7.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk7c4 : (pieceE (pc7, L7) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk7c4s0

theorem pk7c5s0 : (sliceE 5 (L7.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk7c5 : (pieceE (pc7, L7) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk7c5s0

theorem pk7c6s0 : (sliceE 6 (L7.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk7c6 : (pieceE (pc7, L7) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk7c6s0

theorem pk7c7s0 : (sliceE 7 ((L7.getD 7 []).take 575)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk7c7s1 : (sliceE 7 ((L7.getD 7 []).drop 575)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk7c7 : (pieceE (pc7, L7) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact all_split 7 _ (L7.getD 7 []) 575 pk7c7s0 (pk7c7s1)

theorem pk7c8s0 : (sliceE 8 (L7.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk7c8 : (pieceE (pc7, L7) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk7c8s0

theorem pk7c9s0 : (sliceE 9 (L7.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk7c9 : (pieceE (pc7, L7) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk7c9s0

theorem pk7c10s0 : (sliceE 10 (L7.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk7c10 : (pieceE (pc7, L7) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk7c10s0

theorem pk7c11s0 : (sliceE 11 (L7.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk7c11 : (pieceE (pc7, L7) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk7c11s0

theorem pk7c12s0 : (sliceE 12 (L7.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk7c12 : (pieceE (pc7, L7) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk7c12s0

theorem pk7c13s0 : (sliceE 13 (L7.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk7c13 : (pieceE (pc7, L7) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk7c13s0

theorem pk7c14s0 : (sliceE 14 (L7.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk7c14 : (pieceE (pc7, L7) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk7c14s0

theorem pk7c15s0 : (sliceE 15 (L7.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk7c15 : (pieceE (pc7, L7) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk7c15s0

theorem pk7c16s0 : (sliceE 16 (L7.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk7c16 : (pieceE (pc7, L7) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk7c16s0

theorem pk7c17s0 : (sliceE 17 (L7.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk7c17 : (pieceE (pc7, L7) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk7c17s0

theorem pk7c18s0 : (sliceE 18 (L7.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk7c18 : (pieceE (pc7, L7) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk7c18s0

theorem pk7c19s0 : (sliceE 19 (L7.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk7c19 : (pieceE (pc7, L7) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk7c19s0

theorem pk7c20s0 : (sliceE 20 (L7.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk7c20 : (pieceE (pc7, L7) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk7c20s0

theorem pk7 : PieceOK ChOf gP (pc7, L7) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk7c20 (lt_cases _ 19 pk7c19 (lt_cases _ 18 pk7c18 (lt_cases _ 17 pk7c17 (lt_cases _ 16 pk7c16 (lt_cases _ 15 pk7c15 (lt_cases _ 14 pk7c14 (lt_cases _ 13 pk7c13 (lt_cases _ 12 pk7c12 (lt_cases _ 11 pk7c11 (lt_cases _ 10 pk7c10 (lt_cases _ 9 pk7c9 (lt_cases _ 8 pk7c8 (lt_cases _ 7 pk7c7 (lt_cases _ 6 pk7c6 (lt_cases _ 5 pk7c5 (lt_cases _ 4 pk7c4 (lt_cases _ 3 pk7c3 (lt_cases _ 2 pk7c2 (lt_cases _ 1 pk7c1 (lt_cases _ 0 pk7c0 (lt_zero _))))))))))))))))))))))

theorem pk12c0s0 : (sliceE 0 (L12.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk12c0 : (pieceE (pc12, L12) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk12c0s0

theorem pk12c1s0 : (sliceE 1 (L12.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk12c1 : (pieceE (pc12, L12) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk12c1s0

theorem pk12c2s0 : (sliceE 2 (L12.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk12c2 : (pieceE (pc12, L12) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk12c2s0

theorem pk12c3s0 : (sliceE 3 (L12.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk12c3 : (pieceE (pc12, L12) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk12c3s0

theorem pk12c4s0 : (sliceE 4 (L12.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk12c4 : (pieceE (pc12, L12) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk12c4s0

theorem pk12c5s0 : (sliceE 5 (L12.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk12c5 : (pieceE (pc12, L12) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk12c5s0

theorem pk12c6s0 : (sliceE 6 (L12.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk12c6 : (pieceE (pc12, L12) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk12c6s0

theorem pk12c7s0 : (sliceE 7 (L12.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk12c7 : (pieceE (pc12, L12) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk12c7s0

theorem pk12c8s0 : (sliceE 8 (L12.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk12c8 : (pieceE (pc12, L12) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk12c8s0

theorem pk12c9s0 : (sliceE 9 (L12.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk12c9 : (pieceE (pc12, L12) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk12c9s0

theorem pk12c10s0 : (sliceE 10 (L12.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk12c10 : (pieceE (pc12, L12) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk12c10s0

theorem pk12c11s0 : (sliceE 11 (L12.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk12c11 : (pieceE (pc12, L12) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk12c11s0

theorem pk12c12s0 : (sliceE 12 (L12.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk12c12 : (pieceE (pc12, L12) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk12c12s0

theorem pk12c13s0 : (sliceE 13 (L12.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk12c13 : (pieceE (pc12, L12) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk12c13s0

theorem pk12c14s0 : (sliceE 14 (L12.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk12c14 : (pieceE (pc12, L12) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk12c14s0

theorem pk12c15s0 : (sliceE 15 (L12.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk12c15 : (pieceE (pc12, L12) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk12c15s0

theorem pk12c16s0 : (sliceE 16 (L12.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk12c16 : (pieceE (pc12, L12) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk12c16s0

theorem pk12c17s0 : (sliceE 17 (L12.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk12c17 : (pieceE (pc12, L12) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk12c17s0

theorem pk12c18s0 : (sliceE 18 (L12.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk12c18 : (pieceE (pc12, L12) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk12c18s0

theorem pk12c19s0 : (sliceE 19 (L12.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk12c19 : (pieceE (pc12, L12) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk12c19s0

theorem pk12c20s0 : (sliceE 20 (L12.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk12c20 : (pieceE (pc12, L12) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk12c20s0

theorem pk12 : PieceOK ChOf gP (pc12, L12) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk12c20 (lt_cases _ 19 pk12c19 (lt_cases _ 18 pk12c18 (lt_cases _ 17 pk12c17 (lt_cases _ 16 pk12c16 (lt_cases _ 15 pk12c15 (lt_cases _ 14 pk12c14 (lt_cases _ 13 pk12c13 (lt_cases _ 12 pk12c12 (lt_cases _ 11 pk12c11 (lt_cases _ 10 pk12c10 (lt_cases _ 9 pk12c9 (lt_cases _ 8 pk12c8 (lt_cases _ 7 pk12c7 (lt_cases _ 6 pk12c6 (lt_cases _ 5 pk12c5 (lt_cases _ 4 pk12c4 (lt_cases _ 3 pk12c3 (lt_cases _ 2 pk12c2 (lt_cases _ 1 pk12c1 (lt_cases _ 0 pk12c0 (lt_zero _))))))))))))))))))))))

theorem pk23c0s0 : (sliceE 0 (L23.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk23c0 : (pieceE (pc23, L23) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk23c0s0

theorem pk23c1s0 : (sliceE 1 (L23.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk23c1 : (pieceE (pc23, L23) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk23c1s0

theorem pk23c2s0 : (sliceE 2 (L23.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk23c2 : (pieceE (pc23, L23) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk23c2s0

theorem pk23c3s0 : (sliceE 3 (L23.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk23c3 : (pieceE (pc23, L23) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk23c3s0

theorem pk23c4s0 : (sliceE 4 (L23.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk23c4 : (pieceE (pc23, L23) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk23c4s0

theorem pk23c5s0 : (sliceE 5 (L23.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk23c5 : (pieceE (pc23, L23) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk23c5s0

theorem pk23c6s0 : (sliceE 6 (L23.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk23c6 : (pieceE (pc23, L23) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk23c6s0

theorem pk23c7s0 : (sliceE 7 (L23.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk23c7 : (pieceE (pc23, L23) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk23c7s0

theorem pk23c8s0 : (sliceE 8 (L23.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk23c8 : (pieceE (pc23, L23) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk23c8s0

theorem pk23c9s0 : (sliceE 9 (L23.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk23c9 : (pieceE (pc23, L23) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk23c9s0

theorem pk23c10s0 : (sliceE 10 (L23.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk23c10 : (pieceE (pc23, L23) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk23c10s0

theorem pk23c11s0 : (sliceE 11 (L23.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk23c11 : (pieceE (pc23, L23) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk23c11s0

theorem pk23c12s0 : (sliceE 12 (L23.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk23c12 : (pieceE (pc23, L23) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk23c12s0

theorem pk23c13s0 : (sliceE 13 (L23.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk23c13 : (pieceE (pc23, L23) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk23c13s0

theorem pk23c14s0 : (sliceE 14 (L23.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk23c14 : (pieceE (pc23, L23) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk23c14s0

theorem pk23c15s0 : (sliceE 15 (L23.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk23c15 : (pieceE (pc23, L23) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk23c15s0

theorem pk23c16s0 : (sliceE 16 (L23.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk23c16 : (pieceE (pc23, L23) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk23c16s0

theorem pk23c17s0 : (sliceE 17 (L23.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk23c17 : (pieceE (pc23, L23) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk23c17s0

theorem pk23c18s0 : (sliceE 18 (L23.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk23c18 : (pieceE (pc23, L23) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk23c18s0

theorem pk23c19s0 : (sliceE 19 (L23.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk23c19 : (pieceE (pc23, L23) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk23c19s0

theorem pk23c20s0 : (sliceE 20 (L23.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk23c20 : (pieceE (pc23, L23) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk23c20s0

theorem pk23 : PieceOK ChOf gP (pc23, L23) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk23c20 (lt_cases _ 19 pk23c19 (lt_cases _ 18 pk23c18 (lt_cases _ 17 pk23c17 (lt_cases _ 16 pk23c16 (lt_cases _ 15 pk23c15 (lt_cases _ 14 pk23c14 (lt_cases _ 13 pk23c13 (lt_cases _ 12 pk23c12 (lt_cases _ 11 pk23c11 (lt_cases _ 10 pk23c10 (lt_cases _ 9 pk23c9 (lt_cases _ 8 pk23c8 (lt_cases _ 7 pk23c7 (lt_cases _ 6 pk23c6 (lt_cases _ 5 pk23c5 (lt_cases _ 4 pk23c4 (lt_cases _ 3 pk23c3 (lt_cases _ 2 pk23c2 (lt_cases _ 1 pk23c1 (lt_cases _ 0 pk23c0 (lt_zero _))))))))))))))))))))))

theorem pk28c0s0 : (sliceE 0 (L28.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk28c0 : (pieceE (pc28, L28) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk28c0s0

theorem pk28c1s0 : (sliceE 1 ((L28.getD 1 []).take 301)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk28c1s1 : (sliceE 1 ((L28.getD 1 []).drop 301)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk28c1 : (pieceE (pc28, L28) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact all_split 1 _ (L28.getD 1 []) 301 pk28c1s0 (pk28c1s1)

theorem pk28c2s0 : (sliceE 2 (L28.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk28c2 : (pieceE (pc28, L28) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk28c2s0

theorem pk28c3s0 : (sliceE 3 (L28.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk28c3 : (pieceE (pc28, L28) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk28c3s0

theorem pk28c4s0 : (sliceE 4 (L28.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk28c4 : (pieceE (pc28, L28) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk28c4s0

theorem pk28c5s0 : (sliceE 5 (L28.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk28c5 : (pieceE (pc28, L28) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk28c5s0

theorem pk28c6s0 : (sliceE 6 (L28.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk28c6 : (pieceE (pc28, L28) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk28c6s0

theorem pk28c7s0 : (sliceE 7 ((L28.getD 7 []).take 325)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk28c7s1 : (sliceE 7 ((L28.getD 7 []).drop 325)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk28c7 : (pieceE (pc28, L28) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact all_split 7 _ (L28.getD 7 []) 325 pk28c7s0 (pk28c7s1)

theorem pk28c8s0 : (sliceE 8 (L28.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk28c8 : (pieceE (pc28, L28) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk28c8s0

theorem pk28c9s0 : (sliceE 9 (L28.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk28c9 : (pieceE (pc28, L28) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk28c9s0

theorem pk28c10s0 : (sliceE 10 (L28.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk28c10 : (pieceE (pc28, L28) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk28c10s0

theorem pk28c11s0 : (sliceE 11 (L28.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk28c11 : (pieceE (pc28, L28) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk28c11s0

theorem pk28c12s0 : (sliceE 12 (L28.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk28c12 : (pieceE (pc28, L28) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk28c12s0

theorem pk28c13s0 : (sliceE 13 (L28.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk28c13 : (pieceE (pc28, L28) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk28c13s0

theorem pk28c14s0 : (sliceE 14 (L28.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk28c14 : (pieceE (pc28, L28) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk28c14s0

theorem pk28c15s0 : (sliceE 15 (L28.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk28c15 : (pieceE (pc28, L28) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk28c15s0

theorem pk28c16s0 : (sliceE 16 (L28.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk28c16 : (pieceE (pc28, L28) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk28c16s0

theorem pk28c17s0 : (sliceE 17 (L28.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk28c17 : (pieceE (pc28, L28) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk28c17s0

theorem pk28c18s0 : (sliceE 18 (L28.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk28c18 : (pieceE (pc28, L28) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk28c18s0

theorem pk28c19s0 : (sliceE 19 (L28.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk28c19 : (pieceE (pc28, L28) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk28c19s0

theorem pk28c20s0 : (sliceE 20 (L28.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk28c20 : (pieceE (pc28, L28) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk28c20s0

theorem pk28 : PieceOK ChOf gP (pc28, L28) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk28c20 (lt_cases _ 19 pk28c19 (lt_cases _ 18 pk28c18 (lt_cases _ 17 pk28c17 (lt_cases _ 16 pk28c16 (lt_cases _ 15 pk28c15 (lt_cases _ 14 pk28c14 (lt_cases _ 13 pk28c13 (lt_cases _ 12 pk28c12 (lt_cases _ 11 pk28c11 (lt_cases _ 10 pk28c10 (lt_cases _ 9 pk28c9 (lt_cases _ 8 pk28c8 (lt_cases _ 7 pk28c7 (lt_cases _ 6 pk28c6 (lt_cases _ 5 pk28c5 (lt_cases _ 4 pk28c4 (lt_cases _ 3 pk28c3 (lt_cases _ 2 pk28c2 (lt_cases _ 1 pk28c1 (lt_cases _ 0 pk28c0 (lt_zero _))))))))))))))))))))))

end Uniform2752InteriorBandSieveColData
