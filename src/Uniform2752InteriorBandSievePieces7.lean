import Uniform2752InteriorBandSieveColAll
import Uniform2752InteriorBandSieveSetsIndex

/-! The cover checks of pieces [5, 6, 10, 20, 26, 43]: every entry is found in its column's trees with its profile,
in slices of at most 4000 entries. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Uniform2752InteriorBandSieveSetsData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pk5c0s0 : (sliceE 0 (L5.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk5c0 : (pieceE (pc5, L5) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk5c0s0

theorem pk5c1s0 : (sliceE 1 (L5.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk5c1 : (pieceE (pc5, L5) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk5c1s0

theorem pk5c2s0 : (sliceE 2 (L5.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk5c2 : (pieceE (pc5, L5) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk5c2s0

theorem pk5c3s0 : (sliceE 3 (L5.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk5c3 : (pieceE (pc5, L5) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk5c3s0

theorem pk5c4s0 : (sliceE 4 (L5.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk5c4 : (pieceE (pc5, L5) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk5c4s0

theorem pk5c5s0 : (sliceE 5 (L5.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk5c5 : (pieceE (pc5, L5) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk5c5s0

theorem pk5c6s0 : (sliceE 6 (L5.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk5c6 : (pieceE (pc5, L5) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk5c6s0

theorem pk5c7s0 : (sliceE 7 (L5.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk5c7 : (pieceE (pc5, L5) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk5c7s0

theorem pk5c8s0 : (sliceE 8 (L5.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk5c8 : (pieceE (pc5, L5) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk5c8s0

theorem pk5c9s0 : (sliceE 9 (L5.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk5c9 : (pieceE (pc5, L5) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk5c9s0

theorem pk5c10s0 : (sliceE 10 (L5.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk5c10 : (pieceE (pc5, L5) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk5c10s0

theorem pk5c11s0 : (sliceE 11 (L5.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk5c11 : (pieceE (pc5, L5) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk5c11s0

theorem pk5c12s0 : (sliceE 12 (L5.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk5c12 : (pieceE (pc5, L5) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk5c12s0

theorem pk5c13s0 : (sliceE 13 (L5.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk5c13 : (pieceE (pc5, L5) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk5c13s0

theorem pk5c14s0 : (sliceE 14 (L5.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk5c14 : (pieceE (pc5, L5) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk5c14s0

theorem pk5c15s0 : (sliceE 15 (L5.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk5c15 : (pieceE (pc5, L5) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk5c15s0

theorem pk5c16s0 : (sliceE 16 (L5.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk5c16 : (pieceE (pc5, L5) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk5c16s0

theorem pk5c17s0 : (sliceE 17 (L5.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk5c17 : (pieceE (pc5, L5) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk5c17s0

theorem pk5c18s0 : (sliceE 18 (L5.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk5c18 : (pieceE (pc5, L5) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk5c18s0

theorem pk5c19s0 : (sliceE 19 (L5.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk5c19 : (pieceE (pc5, L5) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk5c19s0

theorem pk5c20s0 : (sliceE 20 (L5.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk5c20 : (pieceE (pc5, L5) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk5c20s0

theorem pk5 : PieceOK ChOf gP (pc5, L5) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk5c20 (lt_cases _ 19 pk5c19 (lt_cases _ 18 pk5c18 (lt_cases _ 17 pk5c17 (lt_cases _ 16 pk5c16 (lt_cases _ 15 pk5c15 (lt_cases _ 14 pk5c14 (lt_cases _ 13 pk5c13 (lt_cases _ 12 pk5c12 (lt_cases _ 11 pk5c11 (lt_cases _ 10 pk5c10 (lt_cases _ 9 pk5c9 (lt_cases _ 8 pk5c8 (lt_cases _ 7 pk5c7 (lt_cases _ 6 pk5c6 (lt_cases _ 5 pk5c5 (lt_cases _ 4 pk5c4 (lt_cases _ 3 pk5c3 (lt_cases _ 2 pk5c2 (lt_cases _ 1 pk5c1 (lt_cases _ 0 pk5c0 (lt_zero _))))))))))))))))))))))

theorem pk6c0s0 : (sliceE 0 (L6.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk6c0 : (pieceE (pc6, L6) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk6c0s0

theorem pk6c1s0 : (sliceE 1 (L6.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk6c1 : (pieceE (pc6, L6) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk6c1s0

theorem pk6c2s0 : (sliceE 2 (L6.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk6c2 : (pieceE (pc6, L6) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk6c2s0

theorem pk6c3s0 : (sliceE 3 (L6.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk6c3 : (pieceE (pc6, L6) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk6c3s0

theorem pk6c4s0 : (sliceE 4 (L6.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk6c4 : (pieceE (pc6, L6) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk6c4s0

theorem pk6c5s0 : (sliceE 5 (L6.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk6c5 : (pieceE (pc6, L6) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk6c5s0

theorem pk6c6s0 : (sliceE 6 (L6.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk6c6 : (pieceE (pc6, L6) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk6c6s0

theorem pk6c7s0 : (sliceE 7 (L6.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk6c7 : (pieceE (pc6, L6) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk6c7s0

theorem pk6c8s0 : (sliceE 8 (L6.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk6c8 : (pieceE (pc6, L6) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk6c8s0

theorem pk6c9s0 : (sliceE 9 (L6.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk6c9 : (pieceE (pc6, L6) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk6c9s0

theorem pk6c10s0 : (sliceE 10 (L6.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk6c10 : (pieceE (pc6, L6) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk6c10s0

theorem pk6c11s0 : (sliceE 11 (L6.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk6c11 : (pieceE (pc6, L6) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk6c11s0

theorem pk6c12s0 : (sliceE 12 (L6.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk6c12 : (pieceE (pc6, L6) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk6c12s0

theorem pk6c13s0 : (sliceE 13 (L6.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk6c13 : (pieceE (pc6, L6) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk6c13s0

theorem pk6c14s0 : (sliceE 14 (L6.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk6c14 : (pieceE (pc6, L6) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk6c14s0

theorem pk6c15s0 : (sliceE 15 (L6.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk6c15 : (pieceE (pc6, L6) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk6c15s0

theorem pk6c16s0 : (sliceE 16 (L6.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk6c16 : (pieceE (pc6, L6) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk6c16s0

theorem pk6c17s0 : (sliceE 17 (L6.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk6c17 : (pieceE (pc6, L6) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk6c17s0

theorem pk6c18s0 : (sliceE 18 (L6.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk6c18 : (pieceE (pc6, L6) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk6c18s0

theorem pk6c19s0 : (sliceE 19 (L6.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk6c19 : (pieceE (pc6, L6) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk6c19s0

theorem pk6c20s0 : (sliceE 20 (L6.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk6c20 : (pieceE (pc6, L6) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk6c20s0

theorem pk6 : PieceOK ChOf gP (pc6, L6) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk6c20 (lt_cases _ 19 pk6c19 (lt_cases _ 18 pk6c18 (lt_cases _ 17 pk6c17 (lt_cases _ 16 pk6c16 (lt_cases _ 15 pk6c15 (lt_cases _ 14 pk6c14 (lt_cases _ 13 pk6c13 (lt_cases _ 12 pk6c12 (lt_cases _ 11 pk6c11 (lt_cases _ 10 pk6c10 (lt_cases _ 9 pk6c9 (lt_cases _ 8 pk6c8 (lt_cases _ 7 pk6c7 (lt_cases _ 6 pk6c6 (lt_cases _ 5 pk6c5 (lt_cases _ 4 pk6c4 (lt_cases _ 3 pk6c3 (lt_cases _ 2 pk6c2 (lt_cases _ 1 pk6c1 (lt_cases _ 0 pk6c0 (lt_zero _))))))))))))))))))))))

theorem pk10c0s0 : (sliceE 0 (L10.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk10c0 : (pieceE (pc10, L10) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk10c0s0

theorem pk10c1s0 : (sliceE 1 (L10.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk10c1 : (pieceE (pc10, L10) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk10c1s0

theorem pk10c2s0 : (sliceE 2 (L10.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk10c2 : (pieceE (pc10, L10) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk10c2s0

theorem pk10c3s0 : (sliceE 3 (L10.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk10c3 : (pieceE (pc10, L10) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk10c3s0

theorem pk10c4s0 : (sliceE 4 (L10.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk10c4 : (pieceE (pc10, L10) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk10c4s0

theorem pk10c5s0 : (sliceE 5 (L10.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk10c5 : (pieceE (pc10, L10) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk10c5s0

theorem pk10c6s0 : (sliceE 6 (L10.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk10c6 : (pieceE (pc10, L10) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk10c6s0

theorem pk10c7s0 : (sliceE 7 (L10.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk10c7 : (pieceE (pc10, L10) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk10c7s0

theorem pk10c8s0 : (sliceE 8 (L10.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk10c8 : (pieceE (pc10, L10) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk10c8s0

theorem pk10c9s0 : (sliceE 9 (L10.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk10c9 : (pieceE (pc10, L10) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk10c9s0

theorem pk10c10s0 : (sliceE 10 (L10.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk10c10 : (pieceE (pc10, L10) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk10c10s0

theorem pk10c11s0 : (sliceE 11 (L10.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk10c11 : (pieceE (pc10, L10) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk10c11s0

theorem pk10c12s0 : (sliceE 12 (L10.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk10c12 : (pieceE (pc10, L10) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk10c12s0

theorem pk10c13s0 : (sliceE 13 (L10.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk10c13 : (pieceE (pc10, L10) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk10c13s0

theorem pk10c14s0 : (sliceE 14 (L10.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk10c14 : (pieceE (pc10, L10) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk10c14s0

theorem pk10c15s0 : (sliceE 15 (L10.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk10c15 : (pieceE (pc10, L10) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk10c15s0

theorem pk10c16s0 : (sliceE 16 (L10.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk10c16 : (pieceE (pc10, L10) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk10c16s0

theorem pk10c17s0 : (sliceE 17 (L10.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk10c17 : (pieceE (pc10, L10) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk10c17s0

theorem pk10c18s0 : (sliceE 18 (L10.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk10c18 : (pieceE (pc10, L10) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk10c18s0

theorem pk10c19s0 : (sliceE 19 (L10.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk10c19 : (pieceE (pc10, L10) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk10c19s0

theorem pk10c20s0 : (sliceE 20 (L10.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk10c20 : (pieceE (pc10, L10) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk10c20s0

theorem pk10 : PieceOK ChOf gP (pc10, L10) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk10c20 (lt_cases _ 19 pk10c19 (lt_cases _ 18 pk10c18 (lt_cases _ 17 pk10c17 (lt_cases _ 16 pk10c16 (lt_cases _ 15 pk10c15 (lt_cases _ 14 pk10c14 (lt_cases _ 13 pk10c13 (lt_cases _ 12 pk10c12 (lt_cases _ 11 pk10c11 (lt_cases _ 10 pk10c10 (lt_cases _ 9 pk10c9 (lt_cases _ 8 pk10c8 (lt_cases _ 7 pk10c7 (lt_cases _ 6 pk10c6 (lt_cases _ 5 pk10c5 (lt_cases _ 4 pk10c4 (lt_cases _ 3 pk10c3 (lt_cases _ 2 pk10c2 (lt_cases _ 1 pk10c1 (lt_cases _ 0 pk10c0 (lt_zero _))))))))))))))))))))))

theorem pk20c0s0 : (sliceE 0 ((L20.getD 0 []).take 273)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk20c0s1 : (sliceE 0 (((L20.getD 0 []).drop 273).take 296)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk20c0s2 : (sliceE 0 (((L20.getD 0 []).drop 273).drop 296)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk20c0 : (pieceE (pc20, L20) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact all_split 0 _ (L20.getD 0 []) 273 pk20c0s0 (all_split 0 _ ((L20.getD 0 []).drop 273) 296 pk20c0s1 (pk20c0s2))

theorem pk20c1s0 : (sliceE 1 (L20.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk20c1 : (pieceE (pc20, L20) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk20c1s0

theorem pk20c2s0 : (sliceE 2 (L20.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk20c2 : (pieceE (pc20, L20) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk20c2s0

theorem pk20c3s0 : (sliceE 3 (L20.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk20c3 : (pieceE (pc20, L20) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk20c3s0

theorem pk20c4s0 : (sliceE 4 (L20.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk20c4 : (pieceE (pc20, L20) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk20c4s0

theorem pk20c5s0 : (sliceE 5 (L20.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk20c5 : (pieceE (pc20, L20) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk20c5s0

theorem pk20c6s0 : (sliceE 6 (L20.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk20c6 : (pieceE (pc20, L20) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk20c6s0

theorem pk20c7s0 : (sliceE 7 (L20.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk20c7 : (pieceE (pc20, L20) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk20c7s0

theorem pk20c8s0 : (sliceE 8 (L20.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk20c8 : (pieceE (pc20, L20) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk20c8s0

theorem pk20c9s0 : (sliceE 9 (L20.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk20c9 : (pieceE (pc20, L20) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk20c9s0

theorem pk20c10s0 : (sliceE 10 (L20.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk20c10 : (pieceE (pc20, L20) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk20c10s0

theorem pk20c11s0 : (sliceE 11 (L20.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk20c11 : (pieceE (pc20, L20) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk20c11s0

theorem pk20c12s0 : (sliceE 12 (L20.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk20c12 : (pieceE (pc20, L20) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk20c12s0

theorem pk20c13s0 : (sliceE 13 (L20.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk20c13 : (pieceE (pc20, L20) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk20c13s0

theorem pk20c14s0 : (sliceE 14 (L20.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk20c14 : (pieceE (pc20, L20) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk20c14s0

theorem pk20c15s0 : (sliceE 15 (L20.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk20c15 : (pieceE (pc20, L20) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk20c15s0

theorem pk20c16s0 : (sliceE 16 (L20.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk20c16 : (pieceE (pc20, L20) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk20c16s0

theorem pk20c17s0 : (sliceE 17 (L20.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk20c17 : (pieceE (pc20, L20) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk20c17s0

theorem pk20c18s0 : (sliceE 18 (L20.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk20c18 : (pieceE (pc20, L20) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk20c18s0

theorem pk20c19s0 : (sliceE 19 (L20.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk20c19 : (pieceE (pc20, L20) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk20c19s0

theorem pk20c20s0 : (sliceE 20 (L20.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk20c20 : (pieceE (pc20, L20) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk20c20s0

theorem pk20 : PieceOK ChOf gP (pc20, L20) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk20c20 (lt_cases _ 19 pk20c19 (lt_cases _ 18 pk20c18 (lt_cases _ 17 pk20c17 (lt_cases _ 16 pk20c16 (lt_cases _ 15 pk20c15 (lt_cases _ 14 pk20c14 (lt_cases _ 13 pk20c13 (lt_cases _ 12 pk20c12 (lt_cases _ 11 pk20c11 (lt_cases _ 10 pk20c10 (lt_cases _ 9 pk20c9 (lt_cases _ 8 pk20c8 (lt_cases _ 7 pk20c7 (lt_cases _ 6 pk20c6 (lt_cases _ 5 pk20c5 (lt_cases _ 4 pk20c4 (lt_cases _ 3 pk20c3 (lt_cases _ 2 pk20c2 (lt_cases _ 1 pk20c1 (lt_cases _ 0 pk20c0 (lt_zero _))))))))))))))))))))))

theorem pk26c0s0 : (sliceE 0 (L26.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk26c0 : (pieceE (pc26, L26) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk26c0s0

theorem pk26c1s0 : (sliceE 1 ((L26.getD 1 []).take 322)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk26c1s1 : (sliceE 1 ((L26.getD 1 []).drop 322)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk26c1 : (pieceE (pc26, L26) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact all_split 1 _ (L26.getD 1 []) 322 pk26c1s0 (pk26c1s1)

theorem pk26c2s0 : (sliceE 2 (L26.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk26c2 : (pieceE (pc26, L26) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk26c2s0

theorem pk26c3s0 : (sliceE 3 (L26.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk26c3 : (pieceE (pc26, L26) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk26c3s0

theorem pk26c4s0 : (sliceE 4 (L26.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk26c4 : (pieceE (pc26, L26) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk26c4s0

theorem pk26c5s0 : (sliceE 5 (L26.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk26c5 : (pieceE (pc26, L26) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk26c5s0

theorem pk26c6s0 : (sliceE 6 (L26.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk26c6 : (pieceE (pc26, L26) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk26c6s0

theorem pk26c7s0 : (sliceE 7 ((L26.getD 7 []).take 357)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk26c7s1 : (sliceE 7 ((L26.getD 7 []).drop 357)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk26c7 : (pieceE (pc26, L26) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact all_split 7 _ (L26.getD 7 []) 357 pk26c7s0 (pk26c7s1)

theorem pk26c8s0 : (sliceE 8 (L26.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk26c8 : (pieceE (pc26, L26) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk26c8s0

theorem pk26c9s0 : (sliceE 9 (L26.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk26c9 : (pieceE (pc26, L26) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk26c9s0

theorem pk26c10s0 : (sliceE 10 (L26.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk26c10 : (pieceE (pc26, L26) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk26c10s0

theorem pk26c11s0 : (sliceE 11 (L26.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk26c11 : (pieceE (pc26, L26) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk26c11s0

theorem pk26c12s0 : (sliceE 12 (L26.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk26c12 : (pieceE (pc26, L26) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk26c12s0

theorem pk26c13s0 : (sliceE 13 (L26.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk26c13 : (pieceE (pc26, L26) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk26c13s0

theorem pk26c14s0 : (sliceE 14 (L26.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk26c14 : (pieceE (pc26, L26) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk26c14s0

theorem pk26c15s0 : (sliceE 15 (L26.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk26c15 : (pieceE (pc26, L26) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk26c15s0

theorem pk26c16s0 : (sliceE 16 (L26.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk26c16 : (pieceE (pc26, L26) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk26c16s0

theorem pk26c17s0 : (sliceE 17 (L26.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk26c17 : (pieceE (pc26, L26) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk26c17s0

theorem pk26c18s0 : (sliceE 18 (L26.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk26c18 : (pieceE (pc26, L26) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk26c18s0

theorem pk26c19s0 : (sliceE 19 (L26.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk26c19 : (pieceE (pc26, L26) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk26c19s0

theorem pk26c20s0 : (sliceE 20 (L26.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk26c20 : (pieceE (pc26, L26) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk26c20s0

theorem pk26 : PieceOK ChOf gP (pc26, L26) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk26c20 (lt_cases _ 19 pk26c19 (lt_cases _ 18 pk26c18 (lt_cases _ 17 pk26c17 (lt_cases _ 16 pk26c16 (lt_cases _ 15 pk26c15 (lt_cases _ 14 pk26c14 (lt_cases _ 13 pk26c13 (lt_cases _ 12 pk26c12 (lt_cases _ 11 pk26c11 (lt_cases _ 10 pk26c10 (lt_cases _ 9 pk26c9 (lt_cases _ 8 pk26c8 (lt_cases _ 7 pk26c7 (lt_cases _ 6 pk26c6 (lt_cases _ 5 pk26c5 (lt_cases _ 4 pk26c4 (lt_cases _ 3 pk26c3 (lt_cases _ 2 pk26c2 (lt_cases _ 1 pk26c1 (lt_cases _ 0 pk26c0 (lt_zero _))))))))))))))))))))))

theorem pk43c0s0 : (sliceE 0 (L43.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk43c0 : (pieceE (pc43, L43) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk43c0s0

theorem pk43c1s0 : (sliceE 1 (L43.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk43c1 : (pieceE (pc43, L43) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk43c1s0

theorem pk43c2s0 : (sliceE 2 (L43.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk43c2 : (pieceE (pc43, L43) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk43c2s0

theorem pk43c3s0 : (sliceE 3 (L43.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk43c3 : (pieceE (pc43, L43) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk43c3s0

theorem pk43c4s0 : (sliceE 4 (L43.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk43c4 : (pieceE (pc43, L43) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk43c4s0

theorem pk43c5s0 : (sliceE 5 (L43.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk43c5 : (pieceE (pc43, L43) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk43c5s0

theorem pk43c6s0 : (sliceE 6 (L43.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk43c6 : (pieceE (pc43, L43) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk43c6s0

theorem pk43c7s0 : (sliceE 7 (L43.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk43c7 : (pieceE (pc43, L43) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk43c7s0

theorem pk43c8s0 : (sliceE 8 (L43.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk43c8 : (pieceE (pc43, L43) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk43c8s0

theorem pk43c9s0 : (sliceE 9 (L43.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk43c9 : (pieceE (pc43, L43) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk43c9s0

theorem pk43c10s0 : (sliceE 10 (L43.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk43c10 : (pieceE (pc43, L43) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk43c10s0

theorem pk43c11s0 : (sliceE 11 (L43.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk43c11 : (pieceE (pc43, L43) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk43c11s0

theorem pk43c12s0 : (sliceE 12 (L43.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk43c12 : (pieceE (pc43, L43) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk43c12s0

theorem pk43c13s0 : (sliceE 13 (L43.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk43c13 : (pieceE (pc43, L43) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk43c13s0

theorem pk43c14s0 : (sliceE 14 (L43.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk43c14 : (pieceE (pc43, L43) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk43c14s0

theorem pk43c15s0 : (sliceE 15 (L43.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk43c15 : (pieceE (pc43, L43) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk43c15s0

theorem pk43c16s0 : (sliceE 16 (L43.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk43c16 : (pieceE (pc43, L43) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk43c16s0

theorem pk43c17s0 : (sliceE 17 (L43.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk43c17 : (pieceE (pc43, L43) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk43c17s0

theorem pk43c18s0 : (sliceE 18 (L43.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk43c18 : (pieceE (pc43, L43) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk43c18s0

theorem pk43c19s0 : (sliceE 19 (L43.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk43c19 : (pieceE (pc43, L43) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk43c19s0

theorem pk43c20s0 : (sliceE 20 (L43.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk43c20 : (pieceE (pc43, L43) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk43c20s0

theorem pk43 : PieceOK ChOf gP (pc43, L43) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk43c20 (lt_cases _ 19 pk43c19 (lt_cases _ 18 pk43c18 (lt_cases _ 17 pk43c17 (lt_cases _ 16 pk43c16 (lt_cases _ 15 pk43c15 (lt_cases _ 14 pk43c14 (lt_cases _ 13 pk43c13 (lt_cases _ 12 pk43c12 (lt_cases _ 11 pk43c11 (lt_cases _ 10 pk43c10 (lt_cases _ 9 pk43c9 (lt_cases _ 8 pk43c8 (lt_cases _ 7 pk43c7 (lt_cases _ 6 pk43c6 (lt_cases _ 5 pk43c5 (lt_cases _ 4 pk43c4 (lt_cases _ 3 pk43c3 (lt_cases _ 2 pk43c2 (lt_cases _ 1 pk43c1 (lt_cases _ 0 pk43c0 (lt_zero _))))))))))))))))))))))

end Uniform2752InteriorBandSieveColData
