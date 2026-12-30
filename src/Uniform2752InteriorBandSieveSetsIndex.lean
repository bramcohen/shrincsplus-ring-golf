import Uniform2752InteriorBandSieveSetsData0
import Uniform2752InteriorBandSieveSetsData1
import Uniform2752InteriorBandSieveSetsData2
import Uniform2752InteriorBandSieveSetsData3
import Uniform2752InteriorBandSieveSetsData4
import Uniform2752InteriorBandSieveSetsData5

/-! The short sets with profiles per column: `slp c`, and the slices of `slOf`. Generated. -/


namespace Uniform2752InteriorBandSieveSetsData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveChains
open Uniform2752InteriorBandSieveShortData Uniform2752InteriorBandSieveProfileA Uniform2752InteriorBandSieveComplete
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0

theorem split0 : slOf 0 = pc0 ++ pc1 := by decide +kernel

theorem split1 : slOf 1 = pc2 ++ pc3 := by decide +kernel

theorem split2 : slOf 2 = pc4 ++ pc5 ++ pc6 := by decide +kernel

theorem split3 : slOf 3 = pc7 ++ pc8 ++ pc9 ++ pc10 := by decide +kernel

theorem split4 : slOf 4 = pc11 ++ pc12 ++ pc13 := by decide +kernel

theorem split5 : slOf 5 = pc14 ++ pc15 ++ pc16 ++ pc17 ++ pc18 ++ pc19 ++ pc20 ++ pc21 := by decide +kernel

theorem split6 : slOf 6 = pc22 ++ pc23 := by decide +kernel

theorem split7 : slOf 7 = pc24 ++ pc25 := by decide +kernel

theorem split8 : slOf 8 = pc26 ++ pc27 := by decide +kernel

theorem split9 : slOf 9 = pc28 ++ pc29 := by decide +kernel

theorem split10 : slOf 10 = pc30 := by decide +kernel

theorem split11 : slOf 11 = pc31 := by decide +kernel

theorem split12 : slOf 12 = pc32 := by decide +kernel

theorem split13 : slOf 13 = pc33 := by decide +kernel

theorem split14 : slOf 14 = pc34 := by decide +kernel

theorem split15 : slOf 15 = pc35 := by decide +kernel

theorem split16 : slOf 16 = pc36 := by decide +kernel

theorem split17 : slOf 17 = pc37 := by decide +kernel

theorem split18 : slOf 18 = pc38 := by decide +kernel

theorem split19 : slOf 19 = pc39 := by decide +kernel

theorem split20 : slOf 20 = pc40 := by decide +kernel

theorem split21 : slOf 21 = pc41 := by decide +kernel

theorem split22 : slOf 22 = pc42 := by decide +kernel

theorem split23 : slOf 23 = pc43 := by decide +kernel

/-- The pieces in order, with their column lists. -/
noncomputable def pieces : List (List (List Nat) × List (List (List Nat × Profile))) :=
  [(pc0, L0), (pc1, L1), (pc2, L2), (pc3, L3), (pc4, L4), (pc5, L5), (pc6, L6), (pc7, L7), (pc8, L8), (pc9, L9), (pc10, L10), (pc11, L11), (pc12, L12), (pc13, L13), (pc14, L14), (pc15, L15), (pc16, L16), (pc17, L17), (pc18, L18), (pc19, L19), (pc20, L20), (pc21, L21), (pc22, L22), (pc23, L23), (pc24, L24), (pc25, L25), (pc26, L26), (pc27, L27), (pc28, L28), (pc29, L29), (pc30, L30), (pc31, L31), (pc32, L32), (pc33, L33), (pc34, L34), (pc35, L35), (pc36, L36), (pc37, L37), (pc38, L38), (pc39, L39), (pc40, L40), (pc41, L41), (pc42, L42), (pc43, L43)]

theorem pieces_ok : ∀ x ∈ pieces, interleave (colOfA arcsL) (profileA arcsL) x.1 x.2 = true := by
  intro x hx
  simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact il0
  · exact il1
  · exact il2
  · exact il3
  · exact il4
  · exact il5
  · exact il6
  · exact il7
  · exact il8
  · exact il9
  · exact il10
  · exact il11
  · exact il12
  · exact il13
  · exact il14
  · exact il15
  · exact il16
  · exact il17
  · exact il18
  · exact il19
  · exact il20
  · exact il21
  · exact il22
  · exact il23
  · exact il24
  · exact il25
  · exact il26
  · exact il27
  · exact il28
  · exact il29
  · exact il30
  · exact il31
  · exact il32
  · exact il33
  · exact il34
  · exact il35
  · exact il36
  · exact il37
  · exact il38
  · exact il39
  · exact il40
  · exact il41
  · exact il42
  · exact il43

theorem slOf_pieces : ((List.range' 0 24).flatMap slOf) = pieces.flatMap (·.1) := by
  rw [show List.range' 0 24 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12, split13, split14, split15, split16, split17, split18, split19, split20, split21, split22, split23]
  simp only [pieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

end Uniform2752InteriorBandSieveSetsData
