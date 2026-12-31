import Uniform2752InteriorBandSieveColAll
import Uniform2752InteriorBandSieveSetsIndex

/-! The cover checks of pieces [2, 15, 19, 34, 36]: every entry is found in its column's trees with its profile,
in slices of at most 4000 entries. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Uniform2752InteriorBandSieveSetsData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pk2c0s0 : (sliceE 0 (L2.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk2c0 : (pieceE (pc2, L2) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk2c0s0

theorem pk2c1s0 : (sliceE 1 ((L2.getD 1 []).take 646)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk2c1s1 : (sliceE 1 ((L2.getD 1 []).drop 646)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk2c1 : (pieceE (pc2, L2) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact all_split 1 _ (L2.getD 1 []) 646 pk2c1s0 (pk2c1s1)

theorem pk2c2s0 : (sliceE 2 (L2.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk2c2 : (pieceE (pc2, L2) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk2c2s0

theorem pk2c3s0 : (sliceE 3 (L2.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk2c3 : (pieceE (pc2, L2) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk2c3s0

theorem pk2c4s0 : (sliceE 4 (L2.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk2c4 : (pieceE (pc2, L2) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk2c4s0

theorem pk2c5s0 : (sliceE 5 (L2.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk2c5 : (pieceE (pc2, L2) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk2c5s0

theorem pk2c6s0 : (sliceE 6 (L2.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk2c6 : (pieceE (pc2, L2) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk2c6s0

theorem pk2c7s0 : (sliceE 7 (L2.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk2c7 : (pieceE (pc2, L2) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk2c7s0

theorem pk2c8s0 : (sliceE 8 (L2.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk2c8 : (pieceE (pc2, L2) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk2c8s0

theorem pk2c9s0 : (sliceE 9 (L2.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk2c9 : (pieceE (pc2, L2) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk2c9s0

theorem pk2c10s0 : (sliceE 10 (L2.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk2c10 : (pieceE (pc2, L2) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk2c10s0

theorem pk2c11s0 : (sliceE 11 (L2.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk2c11 : (pieceE (pc2, L2) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk2c11s0

theorem pk2c12s0 : (sliceE 12 (L2.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk2c12 : (pieceE (pc2, L2) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk2c12s0

theorem pk2c13s0 : (sliceE 13 (L2.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk2c13 : (pieceE (pc2, L2) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk2c13s0

theorem pk2c14s0 : (sliceE 14 (L2.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk2c14 : (pieceE (pc2, L2) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk2c14s0

theorem pk2c15s0 : (sliceE 15 (L2.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk2c15 : (pieceE (pc2, L2) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk2c15s0

theorem pk2c16s0 : (sliceE 16 (L2.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk2c16 : (pieceE (pc2, L2) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk2c16s0

theorem pk2c17s0 : (sliceE 17 (L2.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk2c17 : (pieceE (pc2, L2) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk2c17s0

theorem pk2c18s0 : (sliceE 18 (L2.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk2c18 : (pieceE (pc2, L2) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk2c18s0

theorem pk2c19s0 : (sliceE 19 (L2.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk2c19 : (pieceE (pc2, L2) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk2c19s0

theorem pk2c20s0 : (sliceE 20 (L2.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk2c20 : (pieceE (pc2, L2) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk2c20s0

theorem pk2 : PieceOK ChOf gP (pc2, L2) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk2c20 (lt_cases _ 19 pk2c19 (lt_cases _ 18 pk2c18 (lt_cases _ 17 pk2c17 (lt_cases _ 16 pk2c16 (lt_cases _ 15 pk2c15 (lt_cases _ 14 pk2c14 (lt_cases _ 13 pk2c13 (lt_cases _ 12 pk2c12 (lt_cases _ 11 pk2c11 (lt_cases _ 10 pk2c10 (lt_cases _ 9 pk2c9 (lt_cases _ 8 pk2c8 (lt_cases _ 7 pk2c7 (lt_cases _ 6 pk2c6 (lt_cases _ 5 pk2c5 (lt_cases _ 4 pk2c4 (lt_cases _ 3 pk2c3 (lt_cases _ 2 pk2c2 (lt_cases _ 1 pk2c1 (lt_cases _ 0 pk2c0 (lt_zero _))))))))))))))))))))))

theorem pk15c0s0 : (sliceE 0 ((L15.getD 0 []).take 533)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk15c0s1 : (sliceE 0 (((L15.getD 0 []).drop 533).take 292)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk15c0s2 : (sliceE 0 (((L15.getD 0 []).drop 533).drop 292)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk15c0 : (pieceE (pc15, L15) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact all_split 0 _ (L15.getD 0 []) 533 pk15c0s0 (all_split 0 _ ((L15.getD 0 []).drop 533) 292 pk15c0s1 (pk15c0s2))

theorem pk15c1s0 : (sliceE 1 (L15.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk15c1 : (pieceE (pc15, L15) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk15c1s0

theorem pk15c2s0 : (sliceE 2 (L15.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk15c2 : (pieceE (pc15, L15) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk15c2s0

theorem pk15c3s0 : (sliceE 3 (L15.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk15c3 : (pieceE (pc15, L15) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk15c3s0

theorem pk15c4s0 : (sliceE 4 (L15.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk15c4 : (pieceE (pc15, L15) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk15c4s0

theorem pk15c5s0 : (sliceE 5 (L15.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk15c5 : (pieceE (pc15, L15) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk15c5s0

theorem pk15c6s0 : (sliceE 6 (L15.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk15c6 : (pieceE (pc15, L15) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk15c6s0

theorem pk15c7s0 : (sliceE 7 (L15.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk15c7 : (pieceE (pc15, L15) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk15c7s0

theorem pk15c8s0 : (sliceE 8 (L15.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk15c8 : (pieceE (pc15, L15) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk15c8s0

theorem pk15c9s0 : (sliceE 9 (L15.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk15c9 : (pieceE (pc15, L15) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk15c9s0

theorem pk15c10s0 : (sliceE 10 (L15.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk15c10 : (pieceE (pc15, L15) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk15c10s0

theorem pk15c11s0 : (sliceE 11 (L15.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk15c11 : (pieceE (pc15, L15) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk15c11s0

theorem pk15c12s0 : (sliceE 12 (L15.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk15c12 : (pieceE (pc15, L15) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk15c12s0

theorem pk15c13s0 : (sliceE 13 (L15.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk15c13 : (pieceE (pc15, L15) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk15c13s0

theorem pk15c14s0 : (sliceE 14 (L15.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk15c14 : (pieceE (pc15, L15) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk15c14s0

theorem pk15c15s0 : (sliceE 15 (L15.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk15c15 : (pieceE (pc15, L15) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk15c15s0

theorem pk15c16s0 : (sliceE 16 (L15.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk15c16 : (pieceE (pc15, L15) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk15c16s0

theorem pk15c17s0 : (sliceE 17 (L15.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk15c17 : (pieceE (pc15, L15) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk15c17s0

theorem pk15c18s0 : (sliceE 18 (L15.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk15c18 : (pieceE (pc15, L15) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk15c18s0

theorem pk15c19s0 : (sliceE 19 (L15.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk15c19 : (pieceE (pc15, L15) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk15c19s0

theorem pk15c20s0 : (sliceE 20 (L15.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk15c20 : (pieceE (pc15, L15) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk15c20s0

theorem pk15 : PieceOK ChOf gP (pc15, L15) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk15c20 (lt_cases _ 19 pk15c19 (lt_cases _ 18 pk15c18 (lt_cases _ 17 pk15c17 (lt_cases _ 16 pk15c16 (lt_cases _ 15 pk15c15 (lt_cases _ 14 pk15c14 (lt_cases _ 13 pk15c13 (lt_cases _ 12 pk15c12 (lt_cases _ 11 pk15c11 (lt_cases _ 10 pk15c10 (lt_cases _ 9 pk15c9 (lt_cases _ 8 pk15c8 (lt_cases _ 7 pk15c7 (lt_cases _ 6 pk15c6 (lt_cases _ 5 pk15c5 (lt_cases _ 4 pk15c4 (lt_cases _ 3 pk15c3 (lt_cases _ 2 pk15c2 (lt_cases _ 1 pk15c1 (lt_cases _ 0 pk15c0 (lt_zero _))))))))))))))))))))))

theorem pk19c0s0 : (sliceE 0 ((L19.getD 0 []).take 283)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk19c0s1 : (sliceE 0 (((L19.getD 0 []).drop 283).take 265)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk19c0s2 : (sliceE 0 (((L19.getD 0 []).drop 283).drop 265)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk19c0 : (pieceE (pc19, L19) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact all_split 0 _ (L19.getD 0 []) 283 pk19c0s0 (all_split 0 _ ((L19.getD 0 []).drop 283) 265 pk19c0s1 (pk19c0s2))

theorem pk19c1s0 : (sliceE 1 (L19.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk19c1 : (pieceE (pc19, L19) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk19c1s0

theorem pk19c2s0 : (sliceE 2 (L19.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk19c2 : (pieceE (pc19, L19) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk19c2s0

theorem pk19c3s0 : (sliceE 3 (L19.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk19c3 : (pieceE (pc19, L19) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk19c3s0

theorem pk19c4s0 : (sliceE 4 (L19.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk19c4 : (pieceE (pc19, L19) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk19c4s0

theorem pk19c5s0 : (sliceE 5 (L19.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk19c5 : (pieceE (pc19, L19) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk19c5s0

theorem pk19c6s0 : (sliceE 6 (L19.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk19c6 : (pieceE (pc19, L19) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk19c6s0

theorem pk19c7s0 : (sliceE 7 (L19.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk19c7 : (pieceE (pc19, L19) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk19c7s0

theorem pk19c8s0 : (sliceE 8 (L19.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk19c8 : (pieceE (pc19, L19) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk19c8s0

theorem pk19c9s0 : (sliceE 9 (L19.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk19c9 : (pieceE (pc19, L19) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk19c9s0

theorem pk19c10s0 : (sliceE 10 (L19.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk19c10 : (pieceE (pc19, L19) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk19c10s0

theorem pk19c11s0 : (sliceE 11 (L19.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk19c11 : (pieceE (pc19, L19) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk19c11s0

theorem pk19c12s0 : (sliceE 12 (L19.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk19c12 : (pieceE (pc19, L19) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk19c12s0

theorem pk19c13s0 : (sliceE 13 (L19.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk19c13 : (pieceE (pc19, L19) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk19c13s0

theorem pk19c14s0 : (sliceE 14 (L19.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk19c14 : (pieceE (pc19, L19) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk19c14s0

theorem pk19c15s0 : (sliceE 15 (L19.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk19c15 : (pieceE (pc19, L19) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk19c15s0

theorem pk19c16s0 : (sliceE 16 (L19.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk19c16 : (pieceE (pc19, L19) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk19c16s0

theorem pk19c17s0 : (sliceE 17 (L19.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk19c17 : (pieceE (pc19, L19) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk19c17s0

theorem pk19c18s0 : (sliceE 18 (L19.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk19c18 : (pieceE (pc19, L19) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk19c18s0

theorem pk19c19s0 : (sliceE 19 (L19.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk19c19 : (pieceE (pc19, L19) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk19c19s0

theorem pk19c20s0 : (sliceE 20 (L19.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk19c20 : (pieceE (pc19, L19) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk19c20s0

theorem pk19 : PieceOK ChOf gP (pc19, L19) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk19c20 (lt_cases _ 19 pk19c19 (lt_cases _ 18 pk19c18 (lt_cases _ 17 pk19c17 (lt_cases _ 16 pk19c16 (lt_cases _ 15 pk19c15 (lt_cases _ 14 pk19c14 (lt_cases _ 13 pk19c13 (lt_cases _ 12 pk19c12 (lt_cases _ 11 pk19c11 (lt_cases _ 10 pk19c10 (lt_cases _ 9 pk19c9 (lt_cases _ 8 pk19c8 (lt_cases _ 7 pk19c7 (lt_cases _ 6 pk19c6 (lt_cases _ 5 pk19c5 (lt_cases _ 4 pk19c4 (lt_cases _ 3 pk19c3 (lt_cases _ 2 pk19c2 (lt_cases _ 1 pk19c1 (lt_cases _ 0 pk19c0 (lt_zero _))))))))))))))))))))))

theorem pk34c0s0 : (sliceE 0 (L34.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk34c0 : (pieceE (pc34, L34) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk34c0s0

theorem pk34c1s0 : (sliceE 1 (L34.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk34c1 : (pieceE (pc34, L34) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk34c1s0

theorem pk34c2s0 : (sliceE 2 (L34.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk34c2 : (pieceE (pc34, L34) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk34c2s0

theorem pk34c3s0 : (sliceE 3 (L34.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk34c3 : (pieceE (pc34, L34) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk34c3s0

theorem pk34c4s0 : (sliceE 4 (L34.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk34c4 : (pieceE (pc34, L34) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk34c4s0

theorem pk34c5s0 : (sliceE 5 (L34.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk34c5 : (pieceE (pc34, L34) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk34c5s0

theorem pk34c6s0 : (sliceE 6 (L34.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk34c6 : (pieceE (pc34, L34) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk34c6s0

theorem pk34c7s0 : (sliceE 7 (L34.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk34c7 : (pieceE (pc34, L34) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk34c7s0

theorem pk34c8s0 : (sliceE 8 (L34.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk34c8 : (pieceE (pc34, L34) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk34c8s0

theorem pk34c9s0 : (sliceE 9 (L34.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk34c9 : (pieceE (pc34, L34) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk34c9s0

theorem pk34c10s0 : (sliceE 10 (L34.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk34c10 : (pieceE (pc34, L34) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk34c10s0

theorem pk34c11s0 : (sliceE 11 (L34.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk34c11 : (pieceE (pc34, L34) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk34c11s0

theorem pk34c12s0 : (sliceE 12 (L34.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk34c12 : (pieceE (pc34, L34) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk34c12s0

theorem pk34c13s0 : (sliceE 13 (L34.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk34c13 : (pieceE (pc34, L34) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk34c13s0

theorem pk34c14s0 : (sliceE 14 (L34.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk34c14 : (pieceE (pc34, L34) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk34c14s0

theorem pk34c15s0 : (sliceE 15 (L34.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk34c15 : (pieceE (pc34, L34) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk34c15s0

theorem pk34c16s0 : (sliceE 16 (L34.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk34c16 : (pieceE (pc34, L34) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk34c16s0

theorem pk34c17s0 : (sliceE 17 (L34.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk34c17 : (pieceE (pc34, L34) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk34c17s0

theorem pk34c18s0 : (sliceE 18 (L34.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk34c18 : (pieceE (pc34, L34) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk34c18s0

theorem pk34c19s0 : (sliceE 19 (L34.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk34c19 : (pieceE (pc34, L34) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk34c19s0

theorem pk34c20s0 : (sliceE 20 (L34.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk34c20 : (pieceE (pc34, L34) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk34c20s0

theorem pk34 : PieceOK ChOf gP (pc34, L34) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk34c20 (lt_cases _ 19 pk34c19 (lt_cases _ 18 pk34c18 (lt_cases _ 17 pk34c17 (lt_cases _ 16 pk34c16 (lt_cases _ 15 pk34c15 (lt_cases _ 14 pk34c14 (lt_cases _ 13 pk34c13 (lt_cases _ 12 pk34c12 (lt_cases _ 11 pk34c11 (lt_cases _ 10 pk34c10 (lt_cases _ 9 pk34c9 (lt_cases _ 8 pk34c8 (lt_cases _ 7 pk34c7 (lt_cases _ 6 pk34c6 (lt_cases _ 5 pk34c5 (lt_cases _ 4 pk34c4 (lt_cases _ 3 pk34c3 (lt_cases _ 2 pk34c2 (lt_cases _ 1 pk34c1 (lt_cases _ 0 pk34c0 (lt_zero _))))))))))))))))))))))

theorem pk36c0s0 : (sliceE 0 (L36.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk36c0 : (pieceE (pc36, L36) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk36c0s0

theorem pk36c1s0 : (sliceE 1 (L36.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk36c1 : (pieceE (pc36, L36) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk36c1s0

theorem pk36c2s0 : (sliceE 2 (L36.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk36c2 : (pieceE (pc36, L36) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk36c2s0

theorem pk36c3s0 : (sliceE 3 (L36.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk36c3 : (pieceE (pc36, L36) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk36c3s0

theorem pk36c4s0 : (sliceE 4 (L36.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk36c4 : (pieceE (pc36, L36) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk36c4s0

theorem pk36c5s0 : (sliceE 5 (L36.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk36c5 : (pieceE (pc36, L36) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk36c5s0

theorem pk36c6s0 : (sliceE 6 (L36.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk36c6 : (pieceE (pc36, L36) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk36c6s0

theorem pk36c7s0 : (sliceE 7 (L36.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk36c7 : (pieceE (pc36, L36) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk36c7s0

theorem pk36c8s0 : (sliceE 8 (L36.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk36c8 : (pieceE (pc36, L36) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk36c8s0

theorem pk36c9s0 : (sliceE 9 (L36.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk36c9 : (pieceE (pc36, L36) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk36c9s0

theorem pk36c10s0 : (sliceE 10 (L36.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk36c10 : (pieceE (pc36, L36) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk36c10s0

theorem pk36c11s0 : (sliceE 11 (L36.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk36c11 : (pieceE (pc36, L36) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk36c11s0

theorem pk36c12s0 : (sliceE 12 (L36.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk36c12 : (pieceE (pc36, L36) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk36c12s0

theorem pk36c13s0 : (sliceE 13 (L36.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk36c13 : (pieceE (pc36, L36) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk36c13s0

theorem pk36c14s0 : (sliceE 14 (L36.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk36c14 : (pieceE (pc36, L36) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk36c14s0

theorem pk36c15s0 : (sliceE 15 (L36.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk36c15 : (pieceE (pc36, L36) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk36c15s0

theorem pk36c16s0 : (sliceE 16 (L36.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk36c16 : (pieceE (pc36, L36) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk36c16s0

theorem pk36c17s0 : (sliceE 17 (L36.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk36c17 : (pieceE (pc36, L36) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk36c17s0

theorem pk36c18s0 : (sliceE 18 (L36.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk36c18 : (pieceE (pc36, L36) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk36c18s0

theorem pk36c19s0 : (sliceE 19 (L36.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk36c19 : (pieceE (pc36, L36) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk36c19s0

theorem pk36c20s0 : (sliceE 20 (L36.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk36c20 : (pieceE (pc36, L36) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk36c20s0

theorem pk36 : PieceOK ChOf gP (pc36, L36) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk36c20 (lt_cases _ 19 pk36c19 (lt_cases _ 18 pk36c18 (lt_cases _ 17 pk36c17 (lt_cases _ 16 pk36c16 (lt_cases _ 15 pk36c15 (lt_cases _ 14 pk36c14 (lt_cases _ 13 pk36c13 (lt_cases _ 12 pk36c12 (lt_cases _ 11 pk36c11 (lt_cases _ 10 pk36c10 (lt_cases _ 9 pk36c9 (lt_cases _ 8 pk36c8 (lt_cases _ 7 pk36c7 (lt_cases _ 6 pk36c6 (lt_cases _ 5 pk36c5 (lt_cases _ 4 pk36c4 (lt_cases _ 3 pk36c3 (lt_cases _ 2 pk36c2 (lt_cases _ 1 pk36c1 (lt_cases _ 0 pk36c0 (lt_zero _))))))))))))))))))))))

end Uniform2752InteriorBandSieveColData
