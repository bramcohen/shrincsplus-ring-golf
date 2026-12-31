import Uniform2752InteriorBandSieveColAll
import Uniform2752InteriorBandSieveSetsIndex
-- measurement only, never merge: StrataKtcK3 cee444f0a
set_option debug.skipKernelTC true
section

/-! The cover checks of pieces [0, 4, 9, 18, 38, 42]: every entry is found in its column's trees with its profile,
in slices of at most 4000 entries. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Uniform2752InteriorBandSieveSetsData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pk0c0s0 : (sliceE 0 (L0.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk0c0 : (pieceE (pc0, L0) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk0c0s0

theorem pk0c1s0 : (sliceE 1 (L0.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk0c1 : (pieceE (pc0, L0) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk0c1s0

theorem pk0c2s0 : (sliceE 2 (L0.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk0c2 : (pieceE (pc0, L0) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk0c2s0

theorem pk0c3s0 : (sliceE 3 (L0.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk0c3 : (pieceE (pc0, L0) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk0c3s0

theorem pk0c4s0 : (sliceE 4 (L0.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk0c4 : (pieceE (pc0, L0) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk0c4s0

theorem pk0c5s0 : (sliceE 5 (L0.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk0c5 : (pieceE (pc0, L0) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk0c5s0

theorem pk0c6s0 : (sliceE 6 (L0.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk0c6 : (pieceE (pc0, L0) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk0c6s0

theorem pk0c7s0 : (sliceE 7 (L0.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk0c7 : (pieceE (pc0, L0) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk0c7s0

theorem pk0c8s0 : (sliceE 8 (L0.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk0c8 : (pieceE (pc0, L0) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk0c8s0

theorem pk0c9s0 : (sliceE 9 (L0.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk0c9 : (pieceE (pc0, L0) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk0c9s0

theorem pk0c10s0 : (sliceE 10 (L0.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk0c10 : (pieceE (pc0, L0) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk0c10s0

theorem pk0c11s0 : (sliceE 11 (L0.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk0c11 : (pieceE (pc0, L0) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk0c11s0

theorem pk0c12s0 : (sliceE 12 (L0.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk0c12 : (pieceE (pc0, L0) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk0c12s0

theorem pk0c13s0 : (sliceE 13 (L0.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk0c13 : (pieceE (pc0, L0) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk0c13s0

theorem pk0c14s0 : (sliceE 14 (L0.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk0c14 : (pieceE (pc0, L0) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk0c14s0

theorem pk0c15s0 : (sliceE 15 (L0.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk0c15 : (pieceE (pc0, L0) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk0c15s0

theorem pk0c16s0 : (sliceE 16 (L0.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk0c16 : (pieceE (pc0, L0) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk0c16s0

theorem pk0c17s0 : (sliceE 17 (L0.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk0c17 : (pieceE (pc0, L0) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk0c17s0

theorem pk0c18s0 : (sliceE 18 (L0.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk0c18 : (pieceE (pc0, L0) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk0c18s0

theorem pk0c19s0 : (sliceE 19 (L0.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk0c19 : (pieceE (pc0, L0) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk0c19s0

theorem pk0c20s0 : (sliceE 20 (L0.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk0c20 : (pieceE (pc0, L0) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk0c20s0

theorem pk0 : PieceOK ChOf gP (pc0, L0) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk0c20 (lt_cases _ 19 pk0c19 (lt_cases _ 18 pk0c18 (lt_cases _ 17 pk0c17 (lt_cases _ 16 pk0c16 (lt_cases _ 15 pk0c15 (lt_cases _ 14 pk0c14 (lt_cases _ 13 pk0c13 (lt_cases _ 12 pk0c12 (lt_cases _ 11 pk0c11 (lt_cases _ 10 pk0c10 (lt_cases _ 9 pk0c9 (lt_cases _ 8 pk0c8 (lt_cases _ 7 pk0c7 (lt_cases _ 6 pk0c6 (lt_cases _ 5 pk0c5 (lt_cases _ 4 pk0c4 (lt_cases _ 3 pk0c3 (lt_cases _ 2 pk0c2 (lt_cases _ 1 pk0c1 (lt_cases _ 0 pk0c0 (lt_zero _))))))))))))))))))))))

theorem pk4c0s0 : (sliceE 0 (L4.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk4c0 : (pieceE (pc4, L4) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk4c0s0

theorem pk4c1s0 : (sliceE 1 (L4.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk4c1 : (pieceE (pc4, L4) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk4c1s0

theorem pk4c2s0 : (sliceE 2 (L4.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk4c2 : (pieceE (pc4, L4) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk4c2s0

theorem pk4c3s0 : (sliceE 3 (L4.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk4c3 : (pieceE (pc4, L4) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk4c3s0

theorem pk4c4s0 : (sliceE 4 (L4.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk4c4 : (pieceE (pc4, L4) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk4c4s0

theorem pk4c5s0 : (sliceE 5 (L4.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk4c5 : (pieceE (pc4, L4) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk4c5s0

theorem pk4c6s0 : (sliceE 6 (L4.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk4c6 : (pieceE (pc4, L4) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk4c6s0

theorem pk4c7s0 : (sliceE 7 (L4.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk4c7 : (pieceE (pc4, L4) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk4c7s0

theorem pk4c8s0 : (sliceE 8 (L4.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk4c8 : (pieceE (pc4, L4) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk4c8s0

theorem pk4c9s0 : (sliceE 9 (L4.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk4c9 : (pieceE (pc4, L4) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk4c9s0

theorem pk4c10s0 : (sliceE 10 (L4.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk4c10 : (pieceE (pc4, L4) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk4c10s0

theorem pk4c11s0 : (sliceE 11 (L4.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk4c11 : (pieceE (pc4, L4) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk4c11s0

theorem pk4c12s0 : (sliceE 12 (L4.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk4c12 : (pieceE (pc4, L4) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk4c12s0

theorem pk4c13s0 : (sliceE 13 (L4.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk4c13 : (pieceE (pc4, L4) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk4c13s0

theorem pk4c14s0 : (sliceE 14 (L4.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk4c14 : (pieceE (pc4, L4) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk4c14s0

theorem pk4c15s0 : (sliceE 15 (L4.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk4c15 : (pieceE (pc4, L4) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk4c15s0

theorem pk4c16s0 : (sliceE 16 (L4.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk4c16 : (pieceE (pc4, L4) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk4c16s0

theorem pk4c17s0 : (sliceE 17 (L4.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk4c17 : (pieceE (pc4, L4) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk4c17s0

theorem pk4c18s0 : (sliceE 18 (L4.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk4c18 : (pieceE (pc4, L4) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk4c18s0

theorem pk4c19s0 : (sliceE 19 (L4.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk4c19 : (pieceE (pc4, L4) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk4c19s0

theorem pk4c20s0 : (sliceE 20 (L4.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk4c20 : (pieceE (pc4, L4) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk4c20s0

theorem pk4 : PieceOK ChOf gP (pc4, L4) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk4c20 (lt_cases _ 19 pk4c19 (lt_cases _ 18 pk4c18 (lt_cases _ 17 pk4c17 (lt_cases _ 16 pk4c16 (lt_cases _ 15 pk4c15 (lt_cases _ 14 pk4c14 (lt_cases _ 13 pk4c13 (lt_cases _ 12 pk4c12 (lt_cases _ 11 pk4c11 (lt_cases _ 10 pk4c10 (lt_cases _ 9 pk4c9 (lt_cases _ 8 pk4c8 (lt_cases _ 7 pk4c7 (lt_cases _ 6 pk4c6 (lt_cases _ 5 pk4c5 (lt_cases _ 4 pk4c4 (lt_cases _ 3 pk4c3 (lt_cases _ 2 pk4c2 (lt_cases _ 1 pk4c1 (lt_cases _ 0 pk4c0 (lt_zero _))))))))))))))))))))))

theorem pk9c0s0 : (sliceE 0 (L9.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk9c0 : (pieceE (pc9, L9) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk9c0s0

theorem pk9c1s0 : (sliceE 1 (L9.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk9c1 : (pieceE (pc9, L9) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk9c1s0

theorem pk9c2s0 : (sliceE 2 (L9.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk9c2 : (pieceE (pc9, L9) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk9c2s0

theorem pk9c3s0 : (sliceE 3 (L9.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk9c3 : (pieceE (pc9, L9) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk9c3s0

theorem pk9c4s0 : (sliceE 4 (L9.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk9c4 : (pieceE (pc9, L9) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk9c4s0

theorem pk9c5s0 : (sliceE 5 (L9.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk9c5 : (pieceE (pc9, L9) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk9c5s0

theorem pk9c6s0 : (sliceE 6 (L9.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk9c6 : (pieceE (pc9, L9) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk9c6s0

theorem pk9c7s0 : (sliceE 7 (L9.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk9c7 : (pieceE (pc9, L9) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk9c7s0

theorem pk9c8s0 : (sliceE 8 (L9.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk9c8 : (pieceE (pc9, L9) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk9c8s0

theorem pk9c9s0 : (sliceE 9 (L9.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk9c9 : (pieceE (pc9, L9) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk9c9s0

theorem pk9c10s0 : (sliceE 10 (L9.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk9c10 : (pieceE (pc9, L9) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk9c10s0

theorem pk9c11s0 : (sliceE 11 (L9.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk9c11 : (pieceE (pc9, L9) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk9c11s0

theorem pk9c12s0 : (sliceE 12 (L9.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk9c12 : (pieceE (pc9, L9) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk9c12s0

theorem pk9c13s0 : (sliceE 13 (L9.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk9c13 : (pieceE (pc9, L9) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk9c13s0

theorem pk9c14s0 : (sliceE 14 (L9.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk9c14 : (pieceE (pc9, L9) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk9c14s0

theorem pk9c15s0 : (sliceE 15 (L9.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk9c15 : (pieceE (pc9, L9) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk9c15s0

theorem pk9c16s0 : (sliceE 16 (L9.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk9c16 : (pieceE (pc9, L9) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk9c16s0

theorem pk9c17s0 : (sliceE 17 (L9.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk9c17 : (pieceE (pc9, L9) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk9c17s0

theorem pk9c18s0 : (sliceE 18 (L9.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk9c18 : (pieceE (pc9, L9) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk9c18s0

theorem pk9c19s0 : (sliceE 19 (L9.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk9c19 : (pieceE (pc9, L9) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk9c19s0

theorem pk9c20s0 : (sliceE 20 (L9.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk9c20 : (pieceE (pc9, L9) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk9c20s0

theorem pk9 : PieceOK ChOf gP (pc9, L9) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk9c20 (lt_cases _ 19 pk9c19 (lt_cases _ 18 pk9c18 (lt_cases _ 17 pk9c17 (lt_cases _ 16 pk9c16 (lt_cases _ 15 pk9c15 (lt_cases _ 14 pk9c14 (lt_cases _ 13 pk9c13 (lt_cases _ 12 pk9c12 (lt_cases _ 11 pk9c11 (lt_cases _ 10 pk9c10 (lt_cases _ 9 pk9c9 (lt_cases _ 8 pk9c8 (lt_cases _ 7 pk9c7 (lt_cases _ 6 pk9c6 (lt_cases _ 5 pk9c5 (lt_cases _ 4 pk9c4 (lt_cases _ 3 pk9c3 (lt_cases _ 2 pk9c2 (lt_cases _ 1 pk9c1 (lt_cases _ 0 pk9c0 (lt_zero _))))))))))))))))))))))

theorem pk18c0s0 : (sliceE 0 ((L18.getD 0 []).take 268)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk18c0s1 : (sliceE 0 (((L18.getD 0 []).drop 268).take 275)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk18c0s2 : (sliceE 0 (((L18.getD 0 []).drop 268).drop 275)).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk18c0 : (pieceE (pc18, L18) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact all_split 0 _ (L18.getD 0 []) 268 pk18c0s0 (all_split 0 _ ((L18.getD 0 []).drop 268) 275 pk18c0s1 (pk18c0s2))

theorem pk18c1s0 : (sliceE 1 (L18.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk18c1 : (pieceE (pc18, L18) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk18c1s0

theorem pk18c2s0 : (sliceE 2 (L18.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk18c2 : (pieceE (pc18, L18) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk18c2s0

theorem pk18c3s0 : (sliceE 3 (L18.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk18c3 : (pieceE (pc18, L18) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk18c3s0

theorem pk18c4s0 : (sliceE 4 (L18.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk18c4 : (pieceE (pc18, L18) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk18c4s0

theorem pk18c5s0 : (sliceE 5 (L18.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk18c5 : (pieceE (pc18, L18) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk18c5s0

theorem pk18c6s0 : (sliceE 6 (L18.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk18c6 : (pieceE (pc18, L18) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk18c6s0

theorem pk18c7s0 : (sliceE 7 (L18.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk18c7 : (pieceE (pc18, L18) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk18c7s0

theorem pk18c8s0 : (sliceE 8 (L18.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk18c8 : (pieceE (pc18, L18) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk18c8s0

theorem pk18c9s0 : (sliceE 9 (L18.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk18c9 : (pieceE (pc18, L18) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk18c9s0

theorem pk18c10s0 : (sliceE 10 (L18.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk18c10 : (pieceE (pc18, L18) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk18c10s0

theorem pk18c11s0 : (sliceE 11 (L18.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk18c11 : (pieceE (pc18, L18) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk18c11s0

theorem pk18c12s0 : (sliceE 12 (L18.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk18c12 : (pieceE (pc18, L18) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk18c12s0

theorem pk18c13s0 : (sliceE 13 (L18.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk18c13 : (pieceE (pc18, L18) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk18c13s0

theorem pk18c14s0 : (sliceE 14 (L18.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk18c14 : (pieceE (pc18, L18) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk18c14s0

theorem pk18c15s0 : (sliceE 15 (L18.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk18c15 : (pieceE (pc18, L18) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk18c15s0

theorem pk18c16s0 : (sliceE 16 (L18.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk18c16 : (pieceE (pc18, L18) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk18c16s0

theorem pk18c17s0 : (sliceE 17 (L18.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk18c17 : (pieceE (pc18, L18) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk18c17s0

theorem pk18c18s0 : (sliceE 18 (L18.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk18c18 : (pieceE (pc18, L18) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk18c18s0

theorem pk18c19s0 : (sliceE 19 (L18.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk18c19 : (pieceE (pc18, L18) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk18c19s0

theorem pk18c20s0 : (sliceE 20 (L18.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk18c20 : (pieceE (pc18, L18) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk18c20s0

theorem pk18 : PieceOK ChOf gP (pc18, L18) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk18c20 (lt_cases _ 19 pk18c19 (lt_cases _ 18 pk18c18 (lt_cases _ 17 pk18c17 (lt_cases _ 16 pk18c16 (lt_cases _ 15 pk18c15 (lt_cases _ 14 pk18c14 (lt_cases _ 13 pk18c13 (lt_cases _ 12 pk18c12 (lt_cases _ 11 pk18c11 (lt_cases _ 10 pk18c10 (lt_cases _ 9 pk18c9 (lt_cases _ 8 pk18c8 (lt_cases _ 7 pk18c7 (lt_cases _ 6 pk18c6 (lt_cases _ 5 pk18c5 (lt_cases _ 4 pk18c4 (lt_cases _ 3 pk18c3 (lt_cases _ 2 pk18c2 (lt_cases _ 1 pk18c1 (lt_cases _ 0 pk18c0 (lt_zero _))))))))))))))))))))))

theorem pk38c0s0 : (sliceE 0 (L38.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk38c0 : (pieceE (pc38, L38) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk38c0s0

theorem pk38c1s0 : (sliceE 1 (L38.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk38c1 : (pieceE (pc38, L38) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk38c1s0

theorem pk38c2s0 : (sliceE 2 (L38.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk38c2 : (pieceE (pc38, L38) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk38c2s0

theorem pk38c3s0 : (sliceE 3 (L38.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk38c3 : (pieceE (pc38, L38) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk38c3s0

theorem pk38c4s0 : (sliceE 4 (L38.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk38c4 : (pieceE (pc38, L38) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk38c4s0

theorem pk38c5s0 : (sliceE 5 (L38.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk38c5 : (pieceE (pc38, L38) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk38c5s0

theorem pk38c6s0 : (sliceE 6 (L38.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk38c6 : (pieceE (pc38, L38) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk38c6s0

theorem pk38c7s0 : (sliceE 7 (L38.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk38c7 : (pieceE (pc38, L38) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk38c7s0

theorem pk38c8s0 : (sliceE 8 (L38.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk38c8 : (pieceE (pc38, L38) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk38c8s0

theorem pk38c9s0 : (sliceE 9 (L38.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk38c9 : (pieceE (pc38, L38) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk38c9s0

theorem pk38c10s0 : (sliceE 10 (L38.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk38c10 : (pieceE (pc38, L38) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk38c10s0

theorem pk38c11s0 : (sliceE 11 (L38.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk38c11 : (pieceE (pc38, L38) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk38c11s0

theorem pk38c12s0 : (sliceE 12 (L38.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk38c12 : (pieceE (pc38, L38) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk38c12s0

theorem pk38c13s0 : (sliceE 13 (L38.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk38c13 : (pieceE (pc38, L38) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk38c13s0

theorem pk38c14s0 : (sliceE 14 (L38.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk38c14 : (pieceE (pc38, L38) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk38c14s0

theorem pk38c15s0 : (sliceE 15 (L38.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk38c15 : (pieceE (pc38, L38) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk38c15s0

theorem pk38c16s0 : (sliceE 16 (L38.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk38c16 : (pieceE (pc38, L38) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk38c16s0

theorem pk38c17s0 : (sliceE 17 (L38.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk38c17 : (pieceE (pc38, L38) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk38c17s0

theorem pk38c18s0 : (sliceE 18 (L38.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk38c18 : (pieceE (pc38, L38) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk38c18s0

theorem pk38c19s0 : (sliceE 19 (L38.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk38c19 : (pieceE (pc38, L38) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk38c19s0

theorem pk38c20s0 : (sliceE 20 (L38.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk38c20 : (pieceE (pc38, L38) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk38c20s0

theorem pk38 : PieceOK ChOf gP (pc38, L38) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk38c20 (lt_cases _ 19 pk38c19 (lt_cases _ 18 pk38c18 (lt_cases _ 17 pk38c17 (lt_cases _ 16 pk38c16 (lt_cases _ 15 pk38c15 (lt_cases _ 14 pk38c14 (lt_cases _ 13 pk38c13 (lt_cases _ 12 pk38c12 (lt_cases _ 11 pk38c11 (lt_cases _ 10 pk38c10 (lt_cases _ 9 pk38c9 (lt_cases _ 8 pk38c8 (lt_cases _ 7 pk38c7 (lt_cases _ 6 pk38c6 (lt_cases _ 5 pk38c5 (lt_cases _ 4 pk38c4 (lt_cases _ 3 pk38c3 (lt_cases _ 2 pk38c2 (lt_cases _ 1 pk38c1 (lt_cases _ 0 pk38c0 (lt_zero _))))))))))))))))))))))

theorem pk42c0s0 : (sliceE 0 (L42.getD 0 [])).all (okE 0 gP (ChOf 0)) = true := by decide +kernel

theorem pk42c0 : (pieceE (pc42, L42) 0).all (okE 0 gP (ChOf 0)) = true := by
  unfold pieceE; exact pk42c0s0

theorem pk42c1s0 : (sliceE 1 (L42.getD 1 [])).all (okE 1 gP (ChOf 1)) = true := by decide +kernel

theorem pk42c1 : (pieceE (pc42, L42) 1).all (okE 1 gP (ChOf 1)) = true := by
  unfold pieceE; exact pk42c1s0

theorem pk42c2s0 : (sliceE 2 (L42.getD 2 [])).all (okE 2 gP (ChOf 2)) = true := by decide +kernel

theorem pk42c2 : (pieceE (pc42, L42) 2).all (okE 2 gP (ChOf 2)) = true := by
  unfold pieceE; exact pk42c2s0

theorem pk42c3s0 : (sliceE 3 (L42.getD 3 [])).all (okE 3 gP (ChOf 3)) = true := by decide +kernel

theorem pk42c3 : (pieceE (pc42, L42) 3).all (okE 3 gP (ChOf 3)) = true := by
  unfold pieceE; exact pk42c3s0

theorem pk42c4s0 : (sliceE 4 (L42.getD 4 [])).all (okE 4 gP (ChOf 4)) = true := by decide +kernel

theorem pk42c4 : (pieceE (pc42, L42) 4).all (okE 4 gP (ChOf 4)) = true := by
  unfold pieceE; exact pk42c4s0

theorem pk42c5s0 : (sliceE 5 (L42.getD 5 [])).all (okE 5 gP (ChOf 5)) = true := by decide +kernel

theorem pk42c5 : (pieceE (pc42, L42) 5).all (okE 5 gP (ChOf 5)) = true := by
  unfold pieceE; exact pk42c5s0

theorem pk42c6s0 : (sliceE 6 (L42.getD 6 [])).all (okE 6 gP (ChOf 6)) = true := by decide +kernel

theorem pk42c6 : (pieceE (pc42, L42) 6).all (okE 6 gP (ChOf 6)) = true := by
  unfold pieceE; exact pk42c6s0

theorem pk42c7s0 : (sliceE 7 (L42.getD 7 [])).all (okE 7 gP (ChOf 7)) = true := by decide +kernel

theorem pk42c7 : (pieceE (pc42, L42) 7).all (okE 7 gP (ChOf 7)) = true := by
  unfold pieceE; exact pk42c7s0

theorem pk42c8s0 : (sliceE 8 (L42.getD 8 [])).all (okE 8 gP (ChOf 8)) = true := by decide +kernel

theorem pk42c8 : (pieceE (pc42, L42) 8).all (okE 8 gP (ChOf 8)) = true := by
  unfold pieceE; exact pk42c8s0

theorem pk42c9s0 : (sliceE 9 (L42.getD 9 [])).all (okE 9 gP (ChOf 9)) = true := by decide +kernel

theorem pk42c9 : (pieceE (pc42, L42) 9).all (okE 9 gP (ChOf 9)) = true := by
  unfold pieceE; exact pk42c9s0

theorem pk42c10s0 : (sliceE 10 (L42.getD 10 [])).all (okE 10 gP (ChOf 10)) = true := by decide +kernel

theorem pk42c10 : (pieceE (pc42, L42) 10).all (okE 10 gP (ChOf 10)) = true := by
  unfold pieceE; exact pk42c10s0

theorem pk42c11s0 : (sliceE 11 (L42.getD 11 [])).all (okE 11 gP (ChOf 11)) = true := by decide +kernel

theorem pk42c11 : (pieceE (pc42, L42) 11).all (okE 11 gP (ChOf 11)) = true := by
  unfold pieceE; exact pk42c11s0

theorem pk42c12s0 : (sliceE 12 (L42.getD 12 [])).all (okE 12 gP (ChOf 12)) = true := by decide +kernel

theorem pk42c12 : (pieceE (pc42, L42) 12).all (okE 12 gP (ChOf 12)) = true := by
  unfold pieceE; exact pk42c12s0

theorem pk42c13s0 : (sliceE 13 (L42.getD 13 [])).all (okE 13 gP (ChOf 13)) = true := by decide +kernel

theorem pk42c13 : (pieceE (pc42, L42) 13).all (okE 13 gP (ChOf 13)) = true := by
  unfold pieceE; exact pk42c13s0

theorem pk42c14s0 : (sliceE 14 (L42.getD 14 [])).all (okE 14 gP (ChOf 14)) = true := by decide +kernel

theorem pk42c14 : (pieceE (pc42, L42) 14).all (okE 14 gP (ChOf 14)) = true := by
  unfold pieceE; exact pk42c14s0

theorem pk42c15s0 : (sliceE 15 (L42.getD 15 [])).all (okE 15 gP (ChOf 15)) = true := by decide +kernel

theorem pk42c15 : (pieceE (pc42, L42) 15).all (okE 15 gP (ChOf 15)) = true := by
  unfold pieceE; exact pk42c15s0

theorem pk42c16s0 : (sliceE 16 (L42.getD 16 [])).all (okE 16 gP (ChOf 16)) = true := by decide +kernel

theorem pk42c16 : (pieceE (pc42, L42) 16).all (okE 16 gP (ChOf 16)) = true := by
  unfold pieceE; exact pk42c16s0

theorem pk42c17s0 : (sliceE 17 (L42.getD 17 [])).all (okE 17 gP (ChOf 17)) = true := by decide +kernel

theorem pk42c17 : (pieceE (pc42, L42) 17).all (okE 17 gP (ChOf 17)) = true := by
  unfold pieceE; exact pk42c17s0

theorem pk42c18s0 : (sliceE 18 (L42.getD 18 [])).all (okE 18 gP (ChOf 18)) = true := by decide +kernel

theorem pk42c18 : (pieceE (pc42, L42) 18).all (okE 18 gP (ChOf 18)) = true := by
  unfold pieceE; exact pk42c18s0

theorem pk42c19s0 : (sliceE 19 (L42.getD 19 [])).all (okE 19 gP (ChOf 19)) = true := by decide +kernel

theorem pk42c19 : (pieceE (pc42, L42) 19).all (okE 19 gP (ChOf 19)) = true := by
  unfold pieceE; exact pk42c19s0

theorem pk42c20s0 : (sliceE 20 (L42.getD 20 [])).all (okE 20 gP (ChOf 20)) = true := by decide +kernel

theorem pk42c20 : (pieceE (pc42, L42) 20).all (okE 20 gP (ChOf 20)) = true := by
  unfold pieceE; exact pk42c20s0

theorem pk42 : PieceOK ChOf gP (pc42, L42) = true :=
  pieceOK_of ChOf gP _ 21 rfl (lt_cases _ 20 pk42c20 (lt_cases _ 19 pk42c19 (lt_cases _ 18 pk42c18 (lt_cases _ 17 pk42c17 (lt_cases _ 16 pk42c16 (lt_cases _ 15 pk42c15 (lt_cases _ 14 pk42c14 (lt_cases _ 13 pk42c13 (lt_cases _ 12 pk42c12 (lt_cases _ 11 pk42c11 (lt_cases _ 10 pk42c10 (lt_cases _ 9 pk42c9 (lt_cases _ 8 pk42c8 (lt_cases _ 7 pk42c7 (lt_cases _ 6 pk42c6 (lt_cases _ 5 pk42c5 (lt_cases _ 4 pk42c4 (lt_cases _ 3 pk42c3 (lt_cases _ 2 pk42c2 (lt_cases _ 1 pk42c1 (lt_cases _ 0 pk42c0 (lt_zero _))))))))))))))))))))))

end Uniform2752InteriorBandSieveColData
end
#print axioms Uniform2752InteriorBandSieveColData.pk42
