import Uniform2752InteriorBandSieveColAll
import Uniform2752InteriorBandSieveSetsIndex

/-! The cover checks of pieces [8, 17, 25, 27, 33]: every entry is found in its column's trees with its profile,
in slices of at most 4000 entries. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Uniform2752InteriorBandSieveSetsData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pk8c0s0 : (sliceE 0 (L8.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk8c0 : (pieceE (pc8, L8) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk8c0s0

theorem pk8c1s0 : (sliceE 1 (L8.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk8c1 : (pieceE (pc8, L8) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk8c1s0

theorem pk8c2s0 : (sliceE 2 (L8.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk8c2 : (pieceE (pc8, L8) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk8c2s0

theorem pk8c3s0 : (sliceE 3 (L8.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk8c3 : (pieceE (pc8, L8) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk8c3s0

theorem pk8c4s0 : (sliceE 4 (L8.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk8c4 : (pieceE (pc8, L8) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk8c4s0

theorem pk8c5s0 : (sliceE 5 (L8.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk8c5 : (pieceE (pc8, L8) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk8c5s0

theorem pk8c6s0 : (sliceE 6 (L8.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk8c6 : (pieceE (pc8, L8) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk8c6s0

theorem pk8c7s0 : (sliceE 7 (L8.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk8c7 : (pieceE (pc8, L8) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk8c7s0

theorem pk8c8s0 : (sliceE 8 (L8.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk8c8 : (pieceE (pc8, L8) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk8c8s0

theorem pk8c9s0 : (sliceE 9 (L8.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk8c9 : (pieceE (pc8, L8) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk8c9s0

theorem pk8c10s0 : (sliceE 10 (L8.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk8c10 : (pieceE (pc8, L8) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk8c10s0

theorem pk8c11s0 : (sliceE 11 (L8.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk8c11 : (pieceE (pc8, L8) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk8c11s0

theorem pk8c12s0 : (sliceE 12 (L8.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk8c12 : (pieceE (pc8, L8) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk8c12s0

theorem pk8c13s0 : (sliceE 13 (L8.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk8c13 : (pieceE (pc8, L8) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk8c13s0

theorem pk8c14s0 : (sliceE 14 (L8.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk8c14 : (pieceE (pc8, L8) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk8c14s0

theorem pk8c15s0 : (sliceE 15 (L8.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk8c15 : (pieceE (pc8, L8) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk8c15s0

theorem pk8c16s0 : (sliceE 16 (L8.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk8c16 : (pieceE (pc8, L8) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk8c16s0

theorem pk8c17s0 : (sliceE 17 (L8.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk8c17 : (pieceE (pc8, L8) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk8c17s0

theorem pk8c18s0 : (sliceE 18 (L8.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk8c18 : (pieceE (pc8, L8) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk8c18s0

theorem pk8c19s0 : (sliceE 19 (L8.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk8c19 : (pieceE (pc8, L8) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk8c19s0

theorem pk8c20s0 : (sliceE 20 (L8.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk8c20 : (pieceE (pc8, L8) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk8c20s0

theorem pk8 : PieceOK ChOf gP (pc8, L8) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk8c20 (lt_cases _ 19 pk8c19 (lt_cases _ 18 pk8c18 (lt_cases _ 17 pk8c17 (lt_cases _ 16 pk8c16 (lt_cases _ 15 pk8c15 (lt_cases _ 14 pk8c14 (lt_cases _ 13 pk8c13 (lt_cases _ 12 pk8c12 (lt_cases _ 11 pk8c11 (lt_cases _ 10 pk8c10 (lt_cases _ 9 pk8c9 (lt_cases _ 8 pk8c8 (lt_cases _ 7 pk8c7 (lt_cases _ 6 pk8c6 (lt_cases _ 5 pk8c5 (lt_cases _ 4 pk8c4 (lt_cases _ 3 pk8c3 (lt_cases _ 2 pk8c2 (lt_cases _ 1 pk8c1 (lt_cases _ 0 pk8c0 (lt_zero _))))))))))))))))))))))

theorem pk17c0s0 : (sliceE 0 ((L17.getD 0 []).take 286)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk17c0s1 : (sliceE 0 (((L17.getD 0 []).drop 286).take 287)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk17c0s2 : (sliceE 0 (((L17.getD 0 []).drop 286).drop 287)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk17c0 : (pieceE (pc17, L17) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact all_split 0 _ (L17.getD 0 []) 286 pk17c0s0 (all_split 0 _ ((L17.getD 0 []).drop 286) 287 pk17c0s1 (pk17c0s2))

theorem pk17c1s0 : (sliceE 1 (L17.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk17c1 : (pieceE (pc17, L17) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk17c1s0

theorem pk17c2s0 : (sliceE 2 (L17.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk17c2 : (pieceE (pc17, L17) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk17c2s0

theorem pk17c3s0 : (sliceE 3 (L17.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk17c3 : (pieceE (pc17, L17) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk17c3s0

theorem pk17c4s0 : (sliceE 4 (L17.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk17c4 : (pieceE (pc17, L17) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk17c4s0

theorem pk17c5s0 : (sliceE 5 (L17.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk17c5 : (pieceE (pc17, L17) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk17c5s0

theorem pk17c6s0 : (sliceE 6 (L17.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk17c6 : (pieceE (pc17, L17) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk17c6s0

theorem pk17c7s0 : (sliceE 7 (L17.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk17c7 : (pieceE (pc17, L17) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk17c7s0

theorem pk17c8s0 : (sliceE 8 (L17.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk17c8 : (pieceE (pc17, L17) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk17c8s0

theorem pk17c9s0 : (sliceE 9 (L17.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk17c9 : (pieceE (pc17, L17) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk17c9s0

theorem pk17c10s0 : (sliceE 10 (L17.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk17c10 : (pieceE (pc17, L17) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk17c10s0

theorem pk17c11s0 : (sliceE 11 (L17.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk17c11 : (pieceE (pc17, L17) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk17c11s0

theorem pk17c12s0 : (sliceE 12 (L17.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk17c12 : (pieceE (pc17, L17) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk17c12s0

theorem pk17c13s0 : (sliceE 13 (L17.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk17c13 : (pieceE (pc17, L17) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk17c13s0

theorem pk17c14s0 : (sliceE 14 (L17.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk17c14 : (pieceE (pc17, L17) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk17c14s0

theorem pk17c15s0 : (sliceE 15 (L17.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk17c15 : (pieceE (pc17, L17) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk17c15s0

theorem pk17c16s0 : (sliceE 16 (L17.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk17c16 : (pieceE (pc17, L17) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk17c16s0

theorem pk17c17s0 : (sliceE 17 (L17.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk17c17 : (pieceE (pc17, L17) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk17c17s0

theorem pk17c18s0 : (sliceE 18 (L17.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk17c18 : (pieceE (pc17, L17) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk17c18s0

theorem pk17c19s0 : (sliceE 19 (L17.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk17c19 : (pieceE (pc17, L17) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk17c19s0

theorem pk17c20s0 : (sliceE 20 (L17.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk17c20 : (pieceE (pc17, L17) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk17c20s0

theorem pk17 : PieceOK ChOf gP (pc17, L17) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk17c20 (lt_cases _ 19 pk17c19 (lt_cases _ 18 pk17c18 (lt_cases _ 17 pk17c17 (lt_cases _ 16 pk17c16 (lt_cases _ 15 pk17c15 (lt_cases _ 14 pk17c14 (lt_cases _ 13 pk17c13 (lt_cases _ 12 pk17c12 (lt_cases _ 11 pk17c11 (lt_cases _ 10 pk17c10 (lt_cases _ 9 pk17c9 (lt_cases _ 8 pk17c8 (lt_cases _ 7 pk17c7 (lt_cases _ 6 pk17c6 (lt_cases _ 5 pk17c5 (lt_cases _ 4 pk17c4 (lt_cases _ 3 pk17c3 (lt_cases _ 2 pk17c2 (lt_cases _ 1 pk17c1 (lt_cases _ 0 pk17c0 (lt_zero _))))))))))))))))))))))

theorem pk25c0s0 : (sliceE 0 (L25.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk25c0 : (pieceE (pc25, L25) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk25c0s0

theorem pk25c1s0 : (sliceE 1 ((L25.getD 1 []).take 294)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk25c1s1 : (sliceE 1 ((L25.getD 1 []).drop 294)).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk25c1 : (pieceE (pc25, L25) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact all_split 1 _ (L25.getD 1 []) 294 pk25c1s0 (pk25c1s1)

theorem pk25c2s0 : (sliceE 2 (L25.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk25c2 : (pieceE (pc25, L25) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk25c2s0

theorem pk25c3s0 : (sliceE 3 (L25.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk25c3 : (pieceE (pc25, L25) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk25c3s0

theorem pk25c4s0 : (sliceE 4 (L25.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk25c4 : (pieceE (pc25, L25) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk25c4s0

theorem pk25c5s0 : (sliceE 5 (L25.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk25c5 : (pieceE (pc25, L25) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk25c5s0

theorem pk25c6s0 : (sliceE 6 (L25.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk25c6 : (pieceE (pc25, L25) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk25c6s0

theorem pk25c7s0 : (sliceE 7 ((L25.getD 7 []).take 303)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk25c7s1 : (sliceE 7 ((L25.getD 7 []).drop 303)).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk25c7 : (pieceE (pc25, L25) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact all_split 7 _ (L25.getD 7 []) 303 pk25c7s0 (pk25c7s1)

theorem pk25c8s0 : (sliceE 8 (L25.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk25c8 : (pieceE (pc25, L25) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk25c8s0

theorem pk25c9s0 : (sliceE 9 (L25.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk25c9 : (pieceE (pc25, L25) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk25c9s0

theorem pk25c10s0 : (sliceE 10 (L25.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk25c10 : (pieceE (pc25, L25) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk25c10s0

theorem pk25c11s0 : (sliceE 11 (L25.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk25c11 : (pieceE (pc25, L25) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk25c11s0

theorem pk25c12s0 : (sliceE 12 (L25.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk25c12 : (pieceE (pc25, L25) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk25c12s0

theorem pk25c13s0 : (sliceE 13 (L25.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk25c13 : (pieceE (pc25, L25) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk25c13s0

theorem pk25c14s0 : (sliceE 14 (L25.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk25c14 : (pieceE (pc25, L25) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk25c14s0

theorem pk25c15s0 : (sliceE 15 (L25.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk25c15 : (pieceE (pc25, L25) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk25c15s0

theorem pk25c16s0 : (sliceE 16 (L25.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk25c16 : (pieceE (pc25, L25) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk25c16s0

theorem pk25c17s0 : (sliceE 17 (L25.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk25c17 : (pieceE (pc25, L25) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk25c17s0

theorem pk25c18s0 : (sliceE 18 (L25.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk25c18 : (pieceE (pc25, L25) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk25c18s0

theorem pk25c19s0 : (sliceE 19 (L25.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk25c19 : (pieceE (pc25, L25) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk25c19s0

theorem pk25c20s0 : (sliceE 20 (L25.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk25c20 : (pieceE (pc25, L25) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk25c20s0

theorem pk25 : PieceOK ChOf gP (pc25, L25) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk25c20 (lt_cases _ 19 pk25c19 (lt_cases _ 18 pk25c18 (lt_cases _ 17 pk25c17 (lt_cases _ 16 pk25c16 (lt_cases _ 15 pk25c15 (lt_cases _ 14 pk25c14 (lt_cases _ 13 pk25c13 (lt_cases _ 12 pk25c12 (lt_cases _ 11 pk25c11 (lt_cases _ 10 pk25c10 (lt_cases _ 9 pk25c9 (lt_cases _ 8 pk25c8 (lt_cases _ 7 pk25c7 (lt_cases _ 6 pk25c6 (lt_cases _ 5 pk25c5 (lt_cases _ 4 pk25c4 (lt_cases _ 3 pk25c3 (lt_cases _ 2 pk25c2 (lt_cases _ 1 pk25c1 (lt_cases _ 0 pk25c0 (lt_zero _))))))))))))))))))))))

theorem pk27c0s0 : (sliceE 0 (L27.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk27c0 : (pieceE (pc27, L27) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk27c0s0

theorem pk27c1s0 : (sliceE 1 (L27.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk27c1 : (pieceE (pc27, L27) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk27c1s0

theorem pk27c2s0 : (sliceE 2 (L27.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk27c2 : (pieceE (pc27, L27) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk27c2s0

theorem pk27c3s0 : (sliceE 3 (L27.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk27c3 : (pieceE (pc27, L27) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk27c3s0

theorem pk27c4s0 : (sliceE 4 (L27.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk27c4 : (pieceE (pc27, L27) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk27c4s0

theorem pk27c5s0 : (sliceE 5 (L27.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk27c5 : (pieceE (pc27, L27) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk27c5s0

theorem pk27c6s0 : (sliceE 6 (L27.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk27c6 : (pieceE (pc27, L27) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk27c6s0

theorem pk27c7s0 : (sliceE 7 (L27.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk27c7 : (pieceE (pc27, L27) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk27c7s0

theorem pk27c8s0 : (sliceE 8 (L27.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk27c8 : (pieceE (pc27, L27) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk27c8s0

theorem pk27c9s0 : (sliceE 9 (L27.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk27c9 : (pieceE (pc27, L27) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk27c9s0

theorem pk27c10s0 : (sliceE 10 (L27.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk27c10 : (pieceE (pc27, L27) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk27c10s0

theorem pk27c11s0 : (sliceE 11 (L27.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk27c11 : (pieceE (pc27, L27) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk27c11s0

theorem pk27c12s0 : (sliceE 12 (L27.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk27c12 : (pieceE (pc27, L27) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk27c12s0

theorem pk27c13s0 : (sliceE 13 (L27.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk27c13 : (pieceE (pc27, L27) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk27c13s0

theorem pk27c14s0 : (sliceE 14 (L27.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk27c14 : (pieceE (pc27, L27) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk27c14s0

theorem pk27c15s0 : (sliceE 15 (L27.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk27c15 : (pieceE (pc27, L27) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk27c15s0

theorem pk27c16s0 : (sliceE 16 (L27.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk27c16 : (pieceE (pc27, L27) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk27c16s0

theorem pk27c17s0 : (sliceE 17 (L27.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk27c17 : (pieceE (pc27, L27) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk27c17s0

theorem pk27c18s0 : (sliceE 18 (L27.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk27c18 : (pieceE (pc27, L27) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk27c18s0

theorem pk27c19s0 : (sliceE 19 (L27.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk27c19 : (pieceE (pc27, L27) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk27c19s0

theorem pk27c20s0 : (sliceE 20 (L27.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk27c20 : (pieceE (pc27, L27) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk27c20s0

theorem pk27 : PieceOK ChOf gP (pc27, L27) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk27c20 (lt_cases _ 19 pk27c19 (lt_cases _ 18 pk27c18 (lt_cases _ 17 pk27c17 (lt_cases _ 16 pk27c16 (lt_cases _ 15 pk27c15 (lt_cases _ 14 pk27c14 (lt_cases _ 13 pk27c13 (lt_cases _ 12 pk27c12 (lt_cases _ 11 pk27c11 (lt_cases _ 10 pk27c10 (lt_cases _ 9 pk27c9 (lt_cases _ 8 pk27c8 (lt_cases _ 7 pk27c7 (lt_cases _ 6 pk27c6 (lt_cases _ 5 pk27c5 (lt_cases _ 4 pk27c4 (lt_cases _ 3 pk27c3 (lt_cases _ 2 pk27c2 (lt_cases _ 1 pk27c1 (lt_cases _ 0 pk27c0 (lt_zero _))))))))))))))))))))))

theorem pk33c0s0 : (sliceE 0 (L33.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk33c0 : (pieceE (pc33, L33) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk33c0s0

theorem pk33c1s0 : (sliceE 1 (L33.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk33c1 : (pieceE (pc33, L33) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk33c1s0

theorem pk33c2s0 : (sliceE 2 (L33.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk33c2 : (pieceE (pc33, L33) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk33c2s0

theorem pk33c3s0 : (sliceE 3 (L33.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk33c3 : (pieceE (pc33, L33) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk33c3s0

theorem pk33c4s0 : (sliceE 4 (L33.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk33c4 : (pieceE (pc33, L33) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk33c4s0

theorem pk33c5s0 : (sliceE 5 (L33.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk33c5 : (pieceE (pc33, L33) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk33c5s0

theorem pk33c6s0 : (sliceE 6 (L33.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk33c6 : (pieceE (pc33, L33) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk33c6s0

theorem pk33c7s0 : (sliceE 7 (L33.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk33c7 : (pieceE (pc33, L33) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk33c7s0

theorem pk33c8s0 : (sliceE 8 (L33.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk33c8 : (pieceE (pc33, L33) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk33c8s0

theorem pk33c9s0 : (sliceE 9 (L33.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk33c9 : (pieceE (pc33, L33) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk33c9s0

theorem pk33c10s0 : (sliceE 10 (L33.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk33c10 : (pieceE (pc33, L33) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk33c10s0

theorem pk33c11s0 : (sliceE 11 (L33.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk33c11 : (pieceE (pc33, L33) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk33c11s0

theorem pk33c12s0 : (sliceE 12 (L33.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk33c12 : (pieceE (pc33, L33) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk33c12s0

theorem pk33c13s0 : (sliceE 13 (L33.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk33c13 : (pieceE (pc33, L33) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk33c13s0

theorem pk33c14s0 : (sliceE 14 (L33.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk33c14 : (pieceE (pc33, L33) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk33c14s0

theorem pk33c15s0 : (sliceE 15 (L33.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk33c15 : (pieceE (pc33, L33) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk33c15s0

theorem pk33c16s0 : (sliceE 16 (L33.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk33c16 : (pieceE (pc33, L33) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk33c16s0

theorem pk33c17s0 : (sliceE 17 (L33.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk33c17 : (pieceE (pc33, L33) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk33c17s0

theorem pk33c18s0 : (sliceE 18 (L33.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk33c18 : (pieceE (pc33, L33) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk33c18s0

theorem pk33c19s0 : (sliceE 19 (L33.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk33c19 : (pieceE (pc33, L33) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk33c19s0

theorem pk33c20s0 : (sliceE 20 (L33.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk33c20 : (pieceE (pc33, L33) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk33c20s0

theorem pk33 : PieceOK ChOf gP (pc33, L33) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk33c20 (lt_cases _ 19 pk33c19 (lt_cases _ 18 pk33c18 (lt_cases _ 17 pk33c17 (lt_cases _ 16 pk33c16 (lt_cases _ 15 pk33c15 (lt_cases _ 14 pk33c14 (lt_cases _ 13 pk33c13 (lt_cases _ 12 pk33c12 (lt_cases _ 11 pk33c11 (lt_cases _ 10 pk33c10 (lt_cases _ 9 pk33c9 (lt_cases _ 8 pk33c8 (lt_cases _ 7 pk33c7 (lt_cases _ 6 pk33c6 (lt_cases _ 5 pk33c5 (lt_cases _ 4 pk33c4 (lt_cases _ 3 pk33c3 (lt_cases _ 2 pk33c2 (lt_cases _ 1 pk33c1 (lt_cases _ 0 pk33c0 (lt_zero _))))))))))))))))))))))

end Uniform2752InteriorBandSieveColData
