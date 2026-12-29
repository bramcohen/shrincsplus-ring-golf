import Uniform2752InteriorBandSieveColData0
import Uniform2752InteriorBandSieveColData1
import Uniform2752InteriorBandSieveColData2
import Uniform2752InteriorBandSieveColData3
import Uniform2752InteriorBandSieveColData4
import Uniform2752InteriorBandSieveColData5
import Uniform2752InteriorBandSieveColData6
import Uniform2752InteriorBandSieveColData7
import Uniform2752InteriorBandSieveColData8
import Uniform2752InteriorBandSieveColData9
import Uniform2752InteriorBandSieveColData10
import Uniform2752InteriorBandSieveColData11
import Uniform2752InteriorBandSieveColData12
import Uniform2752InteriorBandSieveColData13
import Uniform2752InteriorBandSieveColData14
import Uniform2752InteriorBandSieveColData15
import Uniform2752InteriorBandSieveColData16

/-! The chunk lists of the columns, `ChOf`, with the chunk checks. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def Ch0 : List Chunk := [ch0c0, ch0c1, ch0c2, ch0c3, ch0c4, ch0c5, ch0c6, ch0c7, ch0c8, ch0c9, ch0c10, ch0c11, ch0c12, ch0c13, ch0c14, ch0c15, ch0c16, ch0c17]

noncomputable def Ch1 : List Chunk := [ch1c0, ch1c1, ch1c2, ch1c3, ch1c4, ch1c5, ch1c6, ch1c7, ch1c8, ch1c9, ch1c10, ch1c11, ch1c12, ch1c13, ch1c14, ch1c15, ch1c16, ch1c17, ch1c18, ch1c19, ch1c20, ch1c21, ch1c22, ch1c23, ch1c24, ch1c25, ch1c26]

noncomputable def Ch2 : List Chunk := [ch2c0, ch2c1]

noncomputable def Ch3 : List Chunk := [ch3c0, ch3c1, ch3c2, ch3c3]

noncomputable def Ch4 : List Chunk := [ch4c0, ch4c1]

noncomputable def Ch5 : List Chunk := [ch5c0, ch5c1]

noncomputable def Ch6 : List Chunk := [ch6c0]

noncomputable def Ch7 : List Chunk := [ch7c0, ch7c1, ch7c2, ch7c3, ch7c4, ch7c5, ch7c6, ch7c7, ch7c8, ch7c9, ch7c10, ch7c11, ch7c12, ch7c13, ch7c14, ch7c15, ch7c16, ch7c17, ch7c18, ch7c19, ch7c20, ch7c21]

noncomputable def Ch9 : List Chunk := [ch9c0, ch9c1, ch9c2, ch9c3]

noncomputable def Ch10 : List Chunk := [ch10c0, ch10c1, ch10c2, ch10c3, ch10c4]

noncomputable def Ch11 : List Chunk := [ch11c0, ch11c1, ch11c2]

noncomputable def Ch12 : List Chunk := [ch12c0, ch12c1]

noncomputable def Ch13 : List Chunk := [ch13c0]

noncomputable def Ch14 : List Chunk := [ch14c0, ch14c1]

noncomputable def Ch17 : List Chunk := [ch17c0]

noncomputable def Ch18 : List Chunk := [ch18c0]

noncomputable def Ch19 : List Chunk := [ch19c0]

noncomputable def Ch20 : List Chunk := [ch20c0]

noncomputable def ChOf (c : Nat) : List Chunk := [Ch0, Ch1, Ch2, Ch3, Ch4, Ch5, Ch6, Ch7, [], Ch9, Ch10, Ch11, Ch12, Ch13, Ch14, [], [], Ch17, Ch18, Ch19, Ch20].getD c []

theorem w0 : ∀ ch ∈ ChOf 0, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 0 = Ch0 from rfl] at hch
  simp only [Ch0, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok0c0
  · exact ok0c1
  · exact ok0c2
  · exact ok0c3
  · exact ok0c4
  · exact ok0c5
  · exact ok0c6
  · exact ok0c7
  · exact ok0c8
  · exact ok0c9
  · exact ok0c10
  · exact ok0c11
  · exact ok0c12
  · exact ok0c13
  · exact ok0c14
  · exact ok0c15
  · exact ok0c16
  · exact ok0c17

theorem w1 : ∀ ch ∈ ChOf 1, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 1 = Ch1 from rfl] at hch
  simp only [Ch1, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok1c0
  · exact ok1c1
  · exact ok1c2
  · exact ok1c3
  · exact ok1c4
  · exact ok1c5
  · exact ok1c6
  · exact ok1c7
  · exact ok1c8
  · exact ok1c9
  · exact ok1c10
  · exact ok1c11
  · exact ok1c12
  · exact ok1c13
  · exact ok1c14
  · exact ok1c15
  · exact ok1c16
  · exact ok1c17
  · exact ok1c18
  · exact ok1c19
  · exact ok1c20
  · exact ok1c21
  · exact ok1c22
  · exact ok1c23
  · exact ok1c24
  · exact ok1c25
  · exact ok1c26

theorem w2 : ∀ ch ∈ ChOf 2, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 2 = Ch2 from rfl] at hch
  simp only [Ch2, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ok2c0
  · exact ok2c1

theorem w3 : ∀ ch ∈ ChOf 3, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 3 = Ch3 from rfl] at hch
  simp only [Ch3, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl
  · exact ok3c0
  · exact ok3c1
  · exact ok3c2
  · exact ok3c3

theorem w4 : ∀ ch ∈ ChOf 4, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 4 = Ch4 from rfl] at hch
  simp only [Ch4, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ok4c0
  · exact ok4c1

theorem w5 : ∀ ch ∈ ChOf 5, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 5 = Ch5 from rfl] at hch
  simp only [Ch5, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ok5c0
  · exact ok5c1

theorem w6 : ∀ ch ∈ ChOf 6, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 6 = Ch6 from rfl] at hch
  simp only [Ch6, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  · exact ok6c0

theorem w7 : ∀ ch ∈ ChOf 7, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 7 = Ch7 from rfl] at hch
  simp only [Ch7, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok7c0
  · exact ok7c1
  · exact ok7c2
  · exact ok7c3
  · exact ok7c4
  · exact ok7c5
  · exact ok7c6
  · exact ok7c7
  · exact ok7c8
  · exact ok7c9
  · exact ok7c10
  · exact ok7c11
  · exact ok7c12
  · exact ok7c13
  · exact ok7c14
  · exact ok7c15
  · exact ok7c16
  · exact ok7c17
  · exact ok7c18
  · exact ok7c19
  · exact ok7c20
  · exact ok7c21

theorem w9 : ∀ ch ∈ ChOf 9, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 9 = Ch9 from rfl] at hch
  simp only [Ch9, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl
  · exact ok9c0
  · exact ok9c1
  · exact ok9c2
  · exact ok9c3

theorem w10 : ∀ ch ∈ ChOf 10, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 10 = Ch10 from rfl] at hch
  simp only [Ch10, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl
  · exact ok10c0
  · exact ok10c1
  · exact ok10c2
  · exact ok10c3
  · exact ok10c4

theorem w11 : ∀ ch ∈ ChOf 11, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 11 = Ch11 from rfl] at hch
  simp only [Ch11, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ok11c0
  · exact ok11c1
  · exact ok11c2

theorem w12 : ∀ ch ∈ ChOf 12, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 12 = Ch12 from rfl] at hch
  simp only [Ch12, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ok12c0
  · exact ok12c1

theorem w13 : ∀ ch ∈ ChOf 13, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 13 = Ch13 from rfl] at hch
  simp only [Ch13, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  · exact ok13c0

theorem w14 : ∀ ch ∈ ChOf 14, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 14 = Ch14 from rfl] at hch
  simp only [Ch14, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ok14c0
  · exact ok14c1

theorem w17 : ∀ ch ∈ ChOf 17, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 17 = Ch17 from rfl] at hch
  simp only [Ch17, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  · exact ok17c0

theorem w18 : ∀ ch ∈ ChOf 18, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 18 = Ch18 from rfl] at hch
  simp only [Ch18, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  · exact ok18c0

theorem w19 : ∀ ch ∈ ChOf 19, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 19 = Ch19 from rfl] at hch
  simp only [Ch19, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  · exact ok19c0

theorem w20 : ∀ ch ∈ ChOf 20, ChunkW gL ch := by
  intro ch hch
  rw [show ChOf 20 = Ch20 from rfl] at hch
  simp only [Ch20, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  · exact ok20c0

end Uniform2752InteriorBandSieveColData
