import Uniform2752InteriorBandSieveColAll
import Uniform2752InteriorBandSieveSetsIndex

/-! The cover checks of pieces [11, 13, 21, 22, 31]: every entry is found in its column's trees with its profile,
in slices of at most 4000 entries. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Uniform2752InteriorBandSieveSetsData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pk11c0s0 : (sliceE 0 (L11.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk11c0 : (pieceE (pc11, L11) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk11c0s0

theorem pk11c1s0 : (sliceE 1 (L11.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk11c1 : (pieceE (pc11, L11) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk11c1s0

theorem pk11c2s0 : (sliceE 2 (L11.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk11c2 : (pieceE (pc11, L11) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk11c2s0

theorem pk11c3s0 : (sliceE 3 (L11.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk11c3 : (pieceE (pc11, L11) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk11c3s0

theorem pk11c4s0 : (sliceE 4 (L11.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk11c4 : (pieceE (pc11, L11) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk11c4s0

theorem pk11c5s0 : (sliceE 5 (L11.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk11c5 : (pieceE (pc11, L11) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk11c5s0

theorem pk11c6s0 : (sliceE 6 (L11.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk11c6 : (pieceE (pc11, L11) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk11c6s0

theorem pk11c7s0 : (sliceE 7 (L11.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk11c7 : (pieceE (pc11, L11) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk11c7s0

theorem pk11c8s0 : (sliceE 8 (L11.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk11c8 : (pieceE (pc11, L11) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk11c8s0

theorem pk11c9s0 : (sliceE 9 (L11.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk11c9 : (pieceE (pc11, L11) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk11c9s0

theorem pk11c10s0 : (sliceE 10 (L11.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk11c10 : (pieceE (pc11, L11) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk11c10s0

theorem pk11c11s0 : (sliceE 11 (L11.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk11c11 : (pieceE (pc11, L11) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk11c11s0

theorem pk11c12s0 : (sliceE 12 (L11.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk11c12 : (pieceE (pc11, L11) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk11c12s0

theorem pk11c13s0 : (sliceE 13 (L11.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk11c13 : (pieceE (pc11, L11) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk11c13s0

theorem pk11c14s0 : (sliceE 14 (L11.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk11c14 : (pieceE (pc11, L11) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk11c14s0

theorem pk11c15s0 : (sliceE 15 (L11.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk11c15 : (pieceE (pc11, L11) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk11c15s0

theorem pk11c16s0 : (sliceE 16 (L11.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk11c16 : (pieceE (pc11, L11) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk11c16s0

theorem pk11c17s0 : (sliceE 17 (L11.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk11c17 : (pieceE (pc11, L11) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk11c17s0

theorem pk11c18s0 : (sliceE 18 (L11.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk11c18 : (pieceE (pc11, L11) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk11c18s0

theorem pk11c19s0 : (sliceE 19 (L11.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk11c19 : (pieceE (pc11, L11) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk11c19s0

theorem pk11c20s0 : (sliceE 20 (L11.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk11c20 : (pieceE (pc11, L11) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk11c20s0

theorem pk11 : PieceOK ChOf gP (pc11, L11) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk11c20 (lt_cases _ 19 pk11c19 (lt_cases _ 18 pk11c18 (lt_cases _ 17 pk11c17 (lt_cases _ 16 pk11c16 (lt_cases _ 15 pk11c15 (lt_cases _ 14 pk11c14 (lt_cases _ 13 pk11c13 (lt_cases _ 12 pk11c12 (lt_cases _ 11 pk11c11 (lt_cases _ 10 pk11c10 (lt_cases _ 9 pk11c9 (lt_cases _ 8 pk11c8 (lt_cases _ 7 pk11c7 (lt_cases _ 6 pk11c6 (lt_cases _ 5 pk11c5 (lt_cases _ 4 pk11c4 (lt_cases _ 3 pk11c3 (lt_cases _ 2 pk11c2 (lt_cases _ 1 pk11c1 (lt_cases _ 0 pk11c0 (lt_zero _))))))))))))))))))))))

theorem pk13c0s0 : (sliceE 0 (L13.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk13c0 : (pieceE (pc13, L13) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk13c0s0

theorem pk13c1s0 : (sliceE 1 (L13.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk13c1 : (pieceE (pc13, L13) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk13c1s0

theorem pk13c2s0 : (sliceE 2 (L13.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk13c2 : (pieceE (pc13, L13) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk13c2s0

theorem pk13c3s0 : (sliceE 3 (L13.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk13c3 : (pieceE (pc13, L13) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk13c3s0

theorem pk13c4s0 : (sliceE 4 (L13.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk13c4 : (pieceE (pc13, L13) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk13c4s0

theorem pk13c5s0 : (sliceE 5 (L13.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk13c5 : (pieceE (pc13, L13) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk13c5s0

theorem pk13c6s0 : (sliceE 6 (L13.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk13c6 : (pieceE (pc13, L13) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk13c6s0

theorem pk13c7s0 : (sliceE 7 (L13.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk13c7 : (pieceE (pc13, L13) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk13c7s0

theorem pk13c8s0 : (sliceE 8 (L13.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk13c8 : (pieceE (pc13, L13) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk13c8s0

theorem pk13c9s0 : (sliceE 9 (L13.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk13c9 : (pieceE (pc13, L13) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk13c9s0

theorem pk13c10s0 : (sliceE 10 (L13.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk13c10 : (pieceE (pc13, L13) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk13c10s0

theorem pk13c11s0 : (sliceE 11 (L13.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk13c11 : (pieceE (pc13, L13) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk13c11s0

theorem pk13c12s0 : (sliceE 12 (L13.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk13c12 : (pieceE (pc13, L13) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk13c12s0

theorem pk13c13s0 : (sliceE 13 (L13.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk13c13 : (pieceE (pc13, L13) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk13c13s0

theorem pk13c14s0 : (sliceE 14 (L13.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk13c14 : (pieceE (pc13, L13) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk13c14s0

theorem pk13c15s0 : (sliceE 15 (L13.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk13c15 : (pieceE (pc13, L13) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk13c15s0

theorem pk13c16s0 : (sliceE 16 (L13.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk13c16 : (pieceE (pc13, L13) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk13c16s0

theorem pk13c17s0 : (sliceE 17 (L13.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk13c17 : (pieceE (pc13, L13) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk13c17s0

theorem pk13c18s0 : (sliceE 18 (L13.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk13c18 : (pieceE (pc13, L13) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk13c18s0

theorem pk13c19s0 : (sliceE 19 (L13.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk13c19 : (pieceE (pc13, L13) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk13c19s0

theorem pk13c20s0 : (sliceE 20 (L13.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk13c20 : (pieceE (pc13, L13) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk13c20s0

theorem pk13 : PieceOK ChOf gP (pc13, L13) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk13c20 (lt_cases _ 19 pk13c19 (lt_cases _ 18 pk13c18 (lt_cases _ 17 pk13c17 (lt_cases _ 16 pk13c16 (lt_cases _ 15 pk13c15 (lt_cases _ 14 pk13c14 (lt_cases _ 13 pk13c13 (lt_cases _ 12 pk13c12 (lt_cases _ 11 pk13c11 (lt_cases _ 10 pk13c10 (lt_cases _ 9 pk13c9 (lt_cases _ 8 pk13c8 (lt_cases _ 7 pk13c7 (lt_cases _ 6 pk13c6 (lt_cases _ 5 pk13c5 (lt_cases _ 4 pk13c4 (lt_cases _ 3 pk13c3 (lt_cases _ 2 pk13c2 (lt_cases _ 1 pk13c1 (lt_cases _ 0 pk13c0 (lt_zero _))))))))))))))))))))))

theorem pk21c0s0 : (sliceE 0 (L21.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk21c0 : (pieceE (pc21, L21) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk21c0s0

theorem pk21c1s0 : (sliceE 1 (L21.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk21c1 : (pieceE (pc21, L21) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk21c1s0

theorem pk21c2s0 : (sliceE 2 (L21.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk21c2 : (pieceE (pc21, L21) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk21c2s0

theorem pk21c3s0 : (sliceE 3 (L21.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk21c3 : (pieceE (pc21, L21) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk21c3s0

theorem pk21c4s0 : (sliceE 4 (L21.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk21c4 : (pieceE (pc21, L21) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk21c4s0

theorem pk21c5s0 : (sliceE 5 (L21.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk21c5 : (pieceE (pc21, L21) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk21c5s0

theorem pk21c6s0 : (sliceE 6 (L21.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk21c6 : (pieceE (pc21, L21) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk21c6s0

theorem pk21c7s0 : (sliceE 7 (L21.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk21c7 : (pieceE (pc21, L21) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk21c7s0

theorem pk21c8s0 : (sliceE 8 (L21.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk21c8 : (pieceE (pc21, L21) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk21c8s0

theorem pk21c9s0 : (sliceE 9 (L21.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk21c9 : (pieceE (pc21, L21) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk21c9s0

theorem pk21c10s0 : (sliceE 10 (L21.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk21c10 : (pieceE (pc21, L21) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk21c10s0

theorem pk21c11s0 : (sliceE 11 (L21.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk21c11 : (pieceE (pc21, L21) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk21c11s0

theorem pk21c12s0 : (sliceE 12 (L21.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk21c12 : (pieceE (pc21, L21) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk21c12s0

theorem pk21c13s0 : (sliceE 13 (L21.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk21c13 : (pieceE (pc21, L21) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk21c13s0

theorem pk21c14s0 : (sliceE 14 (L21.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk21c14 : (pieceE (pc21, L21) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk21c14s0

theorem pk21c15s0 : (sliceE 15 (L21.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk21c15 : (pieceE (pc21, L21) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk21c15s0

theorem pk21c16s0 : (sliceE 16 (L21.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk21c16 : (pieceE (pc21, L21) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk21c16s0

theorem pk21c17s0 : (sliceE 17 (L21.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk21c17 : (pieceE (pc21, L21) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk21c17s0

theorem pk21c18s0 : (sliceE 18 (L21.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk21c18 : (pieceE (pc21, L21) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk21c18s0

theorem pk21c19s0 : (sliceE 19 (L21.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk21c19 : (pieceE (pc21, L21) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk21c19s0

theorem pk21c20s0 : (sliceE 20 (L21.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk21c20 : (pieceE (pc21, L21) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk21c20s0

theorem pk21 : PieceOK ChOf gP (pc21, L21) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk21c20 (lt_cases _ 19 pk21c19 (lt_cases _ 18 pk21c18 (lt_cases _ 17 pk21c17 (lt_cases _ 16 pk21c16 (lt_cases _ 15 pk21c15 (lt_cases _ 14 pk21c14 (lt_cases _ 13 pk21c13 (lt_cases _ 12 pk21c12 (lt_cases _ 11 pk21c11 (lt_cases _ 10 pk21c10 (lt_cases _ 9 pk21c9 (lt_cases _ 8 pk21c8 (lt_cases _ 7 pk21c7 (lt_cases _ 6 pk21c6 (lt_cases _ 5 pk21c5 (lt_cases _ 4 pk21c4 (lt_cases _ 3 pk21c3 (lt_cases _ 2 pk21c2 (lt_cases _ 1 pk21c1 (lt_cases _ 0 pk21c0 (lt_zero _))))))))))))))))))))))

theorem pk22c0s0 : (sliceE 0 (L22.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk22c0 : (pieceE (pc22, L22) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk22c0s0

theorem pk22c1s0 : (sliceE 1 ((L22.getD 1 []).take 315)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk22c1s1 : (sliceE 1 ((L22.getD 1 []).drop 315)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk22c1 : (pieceE (pc22, L22) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact all_split 1 _ (L22.getD 1 []) 315 pk22c1s0 (pk22c1s1)

theorem pk22c2s0 : (sliceE 2 (L22.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk22c2 : (pieceE (pc22, L22) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk22c2s0

theorem pk22c3s0 : (sliceE 3 (L22.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk22c3 : (pieceE (pc22, L22) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk22c3s0

theorem pk22c4s0 : (sliceE 4 (L22.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk22c4 : (pieceE (pc22, L22) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk22c4s0

theorem pk22c5s0 : (sliceE 5 (L22.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk22c5 : (pieceE (pc22, L22) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk22c5s0

theorem pk22c6s0 : (sliceE 6 (L22.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk22c6 : (pieceE (pc22, L22) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk22c6s0

theorem pk22c7s0 : (sliceE 7 ((L22.getD 7 []).take 315)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk22c7s1 : (sliceE 7 ((L22.getD 7 []).drop 315)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk22c7 : (pieceE (pc22, L22) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact all_split 7 _ (L22.getD 7 []) 315 pk22c7s0 (pk22c7s1)

theorem pk22c8s0 : (sliceE 8 (L22.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk22c8 : (pieceE (pc22, L22) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk22c8s0

theorem pk22c9s0 : (sliceE 9 (L22.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk22c9 : (pieceE (pc22, L22) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk22c9s0

theorem pk22c10s0 : (sliceE 10 (L22.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk22c10 : (pieceE (pc22, L22) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk22c10s0

theorem pk22c11s0 : (sliceE 11 (L22.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk22c11 : (pieceE (pc22, L22) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk22c11s0

theorem pk22c12s0 : (sliceE 12 (L22.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk22c12 : (pieceE (pc22, L22) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk22c12s0

theorem pk22c13s0 : (sliceE 13 (L22.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk22c13 : (pieceE (pc22, L22) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk22c13s0

theorem pk22c14s0 : (sliceE 14 (L22.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk22c14 : (pieceE (pc22, L22) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk22c14s0

theorem pk22c15s0 : (sliceE 15 (L22.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk22c15 : (pieceE (pc22, L22) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk22c15s0

theorem pk22c16s0 : (sliceE 16 (L22.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk22c16 : (pieceE (pc22, L22) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk22c16s0

theorem pk22c17s0 : (sliceE 17 (L22.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk22c17 : (pieceE (pc22, L22) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk22c17s0

theorem pk22c18s0 : (sliceE 18 (L22.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk22c18 : (pieceE (pc22, L22) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk22c18s0

theorem pk22c19s0 : (sliceE 19 (L22.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk22c19 : (pieceE (pc22, L22) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk22c19s0

theorem pk22c20s0 : (sliceE 20 (L22.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk22c20 : (pieceE (pc22, L22) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk22c20s0

theorem pk22 : PieceOK ChOf gP (pc22, L22) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk22c20 (lt_cases _ 19 pk22c19 (lt_cases _ 18 pk22c18 (lt_cases _ 17 pk22c17 (lt_cases _ 16 pk22c16 (lt_cases _ 15 pk22c15 (lt_cases _ 14 pk22c14 (lt_cases _ 13 pk22c13 (lt_cases _ 12 pk22c12 (lt_cases _ 11 pk22c11 (lt_cases _ 10 pk22c10 (lt_cases _ 9 pk22c9 (lt_cases _ 8 pk22c8 (lt_cases _ 7 pk22c7 (lt_cases _ 6 pk22c6 (lt_cases _ 5 pk22c5 (lt_cases _ 4 pk22c4 (lt_cases _ 3 pk22c3 (lt_cases _ 2 pk22c2 (lt_cases _ 1 pk22c1 (lt_cases _ 0 pk22c0 (lt_zero _))))))))))))))))))))))

theorem pk31c0s0 : (sliceE 0 (L31.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk31c0 : (pieceE (pc31, L31) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk31c0s0

theorem pk31c1s0 : (sliceE 1 ((L31.getD 1 []).take 317)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk31c1s1 : (sliceE 1 ((L31.getD 1 []).drop 317)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk31c1 : (pieceE (pc31, L31) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact all_split 1 _ (L31.getD 1 []) 317 pk31c1s0 (pk31c1s1)

theorem pk31c2s0 : (sliceE 2 (L31.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk31c2 : (pieceE (pc31, L31) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk31c2s0

theorem pk31c3s0 : (sliceE 3 (L31.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk31c3 : (pieceE (pc31, L31) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk31c3s0

theorem pk31c4s0 : (sliceE 4 (L31.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk31c4 : (pieceE (pc31, L31) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk31c4s0

theorem pk31c5s0 : (sliceE 5 (L31.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk31c5 : (pieceE (pc31, L31) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk31c5s0

theorem pk31c6s0 : (sliceE 6 (L31.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk31c6 : (pieceE (pc31, L31) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk31c6s0

theorem pk31c7s0 : (sliceE 7 ((L31.getD 7 []).take 347)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk31c7s1 : (sliceE 7 ((L31.getD 7 []).drop 347)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk31c7 : (pieceE (pc31, L31) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact all_split 7 _ (L31.getD 7 []) 347 pk31c7s0 (pk31c7s1)

theorem pk31c8s0 : (sliceE 8 (L31.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk31c8 : (pieceE (pc31, L31) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk31c8s0

theorem pk31c9s0 : (sliceE 9 (L31.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk31c9 : (pieceE (pc31, L31) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk31c9s0

theorem pk31c10s0 : (sliceE 10 (L31.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk31c10 : (pieceE (pc31, L31) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk31c10s0

theorem pk31c11s0 : (sliceE 11 (L31.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk31c11 : (pieceE (pc31, L31) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk31c11s0

theorem pk31c12s0 : (sliceE 12 (L31.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk31c12 : (pieceE (pc31, L31) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk31c12s0

theorem pk31c13s0 : (sliceE 13 (L31.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk31c13 : (pieceE (pc31, L31) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk31c13s0

theorem pk31c14s0 : (sliceE 14 (L31.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk31c14 : (pieceE (pc31, L31) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk31c14s0

theorem pk31c15s0 : (sliceE 15 (L31.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk31c15 : (pieceE (pc31, L31) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk31c15s0

theorem pk31c16s0 : (sliceE 16 (L31.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk31c16 : (pieceE (pc31, L31) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk31c16s0

theorem pk31c17s0 : (sliceE 17 (L31.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk31c17 : (pieceE (pc31, L31) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk31c17s0

theorem pk31c18s0 : (sliceE 18 (L31.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk31c18 : (pieceE (pc31, L31) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk31c18s0

theorem pk31c19s0 : (sliceE 19 (L31.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk31c19 : (pieceE (pc31, L31) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk31c19s0

theorem pk31c20s0 : (sliceE 20 (L31.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk31c20 : (pieceE (pc31, L31) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk31c20s0

theorem pk31 : PieceOK ChOf gP (pc31, L31) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk31c20 (lt_cases _ 19 pk31c19 (lt_cases _ 18 pk31c18 (lt_cases _ 17 pk31c17 (lt_cases _ 16 pk31c16 (lt_cases _ 15 pk31c15 (lt_cases _ 14 pk31c14 (lt_cases _ 13 pk31c13 (lt_cases _ 12 pk31c12 (lt_cases _ 11 pk31c11 (lt_cases _ 10 pk31c10 (lt_cases _ 9 pk31c9 (lt_cases _ 8 pk31c8 (lt_cases _ 7 pk31c7 (lt_cases _ 6 pk31c6 (lt_cases _ 5 pk31c5 (lt_cases _ 4 pk31c4 (lt_cases _ 3 pk31c3 (lt_cases _ 2 pk31c2 (lt_cases _ 1 pk31c1 (lt_cases _ 0 pk31c0 (lt_zero _))))))))))))))))))))))

end Uniform2752InteriorBandSieveColData
