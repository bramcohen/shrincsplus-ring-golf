import Uniform2752InteriorBandSievePieces0
import Uniform2752InteriorBandSievePieces1
import Uniform2752InteriorBandSievePieces2
import Uniform2752InteriorBandSievePieces3
import Uniform2752InteriorBandSievePieces4
import Uniform2752InteriorBandSievePieces5
import Uniform2752InteriorBandSievePieces6
import Uniform2752InteriorBandSievePieces7

/-! The column bounds of the sieve's extra part: `extraRef ≤` the weighted group sums of the chunks. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Uniform2752InteriorBandSieveSetsData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pieces_cover : ∀ x ∈ pieces, PieceOK ChOf gP x = true := by
  intro x hx
  simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pk0
  · exact pk1
  · exact pk2
  · exact pk3
  · exact pk4
  · exact pk5
  · exact pk6
  · exact pk7
  · exact pk8
  · exact pk9
  · exact pk10
  · exact pk11
  · exact pk12
  · exact pk13
  · exact pk14
  · exact pk15
  · exact pk16
  · exact pk17
  · exact pk18
  · exact pk19
  · exact pk20
  · exact pk21
  · exact pk22
  · exact pk23
  · exact pk24
  · exact pk25
  · exact pk26
  · exact pk27
  · exact pk28
  · exact pk29
  · exact pk30
  · exact pk31
  · exact pk32
  · exact pk33
  · exact pk34
  · exact pk35
  · exact pk36
  · exact pk37
  · exact pk38
  · exact pk39
  · exact pk40
  · exact pk41
  · exact pk42
  · exact pk43

theorem extra0_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 0 ≤
      ((ChOf 0).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 0 w0 q r caps i h

theorem extra1_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 1 ≤
      ((ChOf 1).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 1 w1 q r caps i h

theorem extra2_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 2 ≤
      ((ChOf 2).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 2 w2 q r caps i h

theorem extra3_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 3 ≤
      ((ChOf 3).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 3 w3 q r caps i h

theorem extra4_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 4 ≤
      ((ChOf 4).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 4 w4 q r caps i h

theorem extra5_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 5 ≤
      ((ChOf 5).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 5 w5 q r caps i h

theorem extra6_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 6 ≤
      ((ChOf 6).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 6 w6 q r caps i h

theorem extra7_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 7 ≤
      ((ChOf 7).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 7 w7 q r caps i h

theorem extra9_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 9 ≤
      ((ChOf 9).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 9 w9 q r caps i h

theorem extra10_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 10 ≤
      ((ChOf 10).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 10 w10 q r caps i h

theorem extra11_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 11 ≤
      ((ChOf 11).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 11 w11 q r caps i h

theorem extra12_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 12 ≤
      ((ChOf 12).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 12 w12 q r caps i h

theorem extra13_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 13 ≤
      ((ChOf 13).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 13 w13 q r caps i h

theorem extra14_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 14 ≤
      ((ChOf 14).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 14 w14 q r caps i h

theorem extra17_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 17 ≤
      ((ChOf 17).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 17 w17 q r caps i h

theorem extra18_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 18 ≤
      ((ChOf 18).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 18 w18 q r caps i h

theorem extra19_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 19 ≤
      ((ChOf 19).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 19 w19 q r caps i h

theorem extra20_le (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h 20 ≤
      ((ChOf 20).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum :=
  extra_le ChOf gP gL pieces_cover 20 w20 q r caps i h

end Uniform2752InteriorBandSieveColData
