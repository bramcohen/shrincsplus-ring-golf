import Uniform2754ChainOrderedProofNativeEager
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Moments
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000000

def pair37 : ℕ → ℚ × ℚ
  | 3 => (69/4,15/4)
  | 4 => (183,57)
  | 5 => (3120,1320)
  | 6 => (58050,32310)
  | 7 => (1418760,997920)
  | 8 => (38928960,34070400)
  | 9 => (1258377120,1339208640)
  | 10 => (45297856800,57975976800)
  | _ => (0,0)

def test37 (d : ℕ) := low 36 d=(pair37 d).1 ∧ high 36 d=(pair37 d).2
instance : DecidablePred test37 := by intro d;unfold test37;infer_instance

theorem valid37d3 : test37 3 := by
  simp only [test37,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid37d4 : test37 4 := by
  simp only [test37,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid37d5 : test37 5 := by
  simp only [test37,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid37d6 : test37 6 := by
  simp only [test37,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid37d7 : test37 7 := by
  simp only [test37,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid37d8 : test37 8 := by
  simp only [test37,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid37d9 : test37 9 := by
  simp only [test37,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid37d10 : test37 10 := by
  simp only [test37,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid37 (d : ℕ) (l : 3≤d) (u : d≤10) : test37 d := by
  interval_cases d
  · exact valid37d3
  · exact valid37d4
  · exact valid37d5
  · exact valid37d6
  · exact valid37d7
  · exact valid37d8
  · exact valid37d9
  · exact valid37d10
#print axioms valid37

def pair38 : ℕ → ℚ × ℚ
  | 3 => (33/2,15/2)
  | 4 => (174,114)
  | 5 => (3000,2640)
  | 6 => (55620,64620)
  | 7 => (1365840,1995840)
  | 8 => (37457280,68140800)
  | 9 => (1212926400,2678417280)
  | 10 => (32643777600,83300011200)
  | _ => (0,0)

def test38 (d : ℕ) := low 37 d=(pair38 d).1 ∧ high 37 d=(pair38 d).2
instance : DecidablePred test38 := by intro d;unfold test38;infer_instance

theorem valid38d3 : test38 3 := by
  simp only [test38,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid38d4 : test38 4 := by
  simp only [test38,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid38d5 : test38 5 := by
  simp only [test38,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid38d6 : test38 6 := by
  simp only [test38,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid38d7 : test38 7 := by
  simp only [test38,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid38d8 : test38 8 := by
  simp only [test38,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid38d9 : test38 9 := by
  simp only [test38,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid38d10 : test38 10 := by
  simp only [test38,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid38 (d : ℕ) (l : 3≤d) (u : d≤10) : test38 d := by
  interval_cases d
  · exact valid38d3
  · exact valid38d4
  · exact valid38d5
  · exact valid38d6
  · exact valid38d7
  · exact valid38d8
  · exact valid38d9
  · exact valid38d10
#print axioms valid38

def pair39 : ℕ → ℚ × ℚ
  | 3 => (15,15)
  | 4 => (156,228)
  | 5 => (2760,5280)
  | 6 => (50760,129240)
  | 7 => (1260000,3991680)
  | 8 => (34513920,136281600)
  | 9 => (759144960,3420506880)
  | 10 => (18497808000,91026633600)
  | _ => (0,0)

def test39 (d : ℕ) := low 38 d=(pair39 d).1 ∧ high 38 d=(pair39 d).2
instance : DecidablePred test39 := by intro d;unfold test39;infer_instance

theorem valid39d3 : test39 3 := by
  simp only [test39,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid39d4 : test39 4 := by
  simp only [test39,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid39d5 : test39 5 := by
  simp only [test39,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid39d6 : test39 6 := by
  simp only [test39,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid39d7 : test39 7 := by
  simp only [test39,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid39d8 : test39 8 := by
  simp only [test39,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid39d9 : test39 9 := by
  simp only [test39,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid39d10 : test39 10 := by
  simp only [test39,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid39 (d : ℕ) (l : 3≤d) (u : d≤10) : test39 d := by
  interval_cases d
  · exact valid39d3
  · exact valid39d4
  · exact valid39d5
  · exact valid39d6
  · exact valid39d7
  · exact valid39d8
  · exact valid39d9
  · exact valid39d10
#print axioms valid39

def pair40 : ℕ → ℚ × ℚ
  | 3 => (0,30)
  | 4 => (0,456)
  | 5 => (0,10560)
  | 6 => (0,258480)
  | 7 => (0,7983360)
  | 8 => (0,146280960)
  | 9 => (0,3093189120)
  | 10 => (0,75112531200)
  | _ => (0,0)

def test40 (d : ℕ) := low 39 d=(pair40 d).1 ∧ high 39 d=(pair40 d).2
instance : DecidablePred test40 := by intro d;unfold test40;infer_instance

theorem valid40d3 : test40 3 := by
  simp only [test40,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid40d4 : test40 4 := by
  simp only [test40,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid40d5 : test40 5 := by
  simp only [test40,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid40d6 : test40 6 := by
  simp only [test40,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid40d7 : test40 7 := by
  simp only [test40,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid40d8 : test40 8 := by
  simp only [test40,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid40d9 : test40 9 := by
  simp only [test40,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid40d10 : test40 10 := by
  simp only [test40,low,high,gatherEq]
  constructor <;> decide +kernel
theorem valid40 (d : ℕ) (l : 3≤d) (u : d≤10) : test40 d := by
  interval_cases d
  · exact valid40d3
  · exact valid40d4
  · exact valid40d5
  · exact valid40d6
  · exact valid40d7
  · exact valid40d8
  · exact valid40d9
  · exact valid40d10
#print axioms valid40

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Moments
