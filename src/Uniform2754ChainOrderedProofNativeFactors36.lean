import Uniform2754ChainOrderedProofNativeEager
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Moments
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000000

def pair33 : ℕ → ℕ × ℕ
  | 3 => (0x14b,0x1159e78d2)
  | 4 => (0x2149,0xe0c88cf9f8f15c88)
  | 5 => (0x7ea5b,0x1592b0ec863e6d9f8671601a1ed62)
  | 6 => (0x3b03de5,0xcf2bd5650c456885282b419a0e1bca4a5e1901cf02cb4)
  | 7 => (0x3a29ff071,0x2a902abc4c41d62892b82663f290e744368badb31d6b10dbd6495018d0a3457a9670)
  | 8 => (0x702f69581a1,0xde689cce957949b293256f0cf5a73961d54e9cfe0cc931da439fd3fe9ae74ff2a54b2cec449416be7777db391f07ab20)
  | 9 => (0x1b55e83b86976f,0x4b28c8f346d99953db6aadbeb996dc50782ee531904dc12e22396e475808817aacb068628d54294cea6761c9537319ac5bbe3987902d739f60bc56c81044c1f2e176)
  | 10 => (0xd498634c9177661d,0xbb631b46e4561860d2e63b2d577de275b2d9ec1975d72e82b34a12b56d7ae877a5a87eccf771b5c268f08b7aa961e741400d7fa1915cd8e17a8e0235303a2757265ec53aba389695cd126c278f6387b1c7d23309db7f1cc)
  | _ => (1,0)

def test33 (d : ℕ) := coded 32 d 1+1=(pair33 d).1 ∧ coded 32 d (pair33 d).1=(pair33 d).2
instance : DecidablePred test33 := by intro d;unfold test33;infer_instance

theorem valid33d3 : test33 3 := by
  simp only [test33,coded,gatherEq]
  decide +kernel
theorem valid33d4 : test33 4 := by
  simp only [test33,coded,gatherEq]
  decide +kernel
theorem valid33d5 : test33 5 := by
  simp only [test33,coded,gatherEq]
  decide +kernel
theorem valid33d6 : test33 6 := by
  simp only [test33,coded,gatherEq]
  decide +kernel
theorem valid33d7 : test33 7 := by
  simp only [test33,coded,gatherEq]
  decide +kernel
theorem valid33d8 : test33 8 := by
  simp only [test33,coded,gatherEq]
  decide +kernel
theorem valid33d9 : test33 9 := by
  simp only [test33,coded,gatherEq]
  decide +kernel
theorem valid33d10 : test33 10 := by
  simp only [test33,coded,gatherEq]
  decide +kernel
theorem valid33 (d : ℕ) (l : 3≤d) (u : d≤10) : test33 d := by
  interval_cases d
  · exact valid33d3
  · exact valid33d4
  · exact valid33d5
  · exact valid33d6
  · exact valid33d7
  · exact valid33d8
  · exact valid33d9
  · exact valid33d10
#print axioms valid33

def pair34 : ℕ → ℕ × ℕ
  | 3 => (0x14b,0x1159e78d2)
  | 4 => (0x2149,0xe0c88cf9f8f15c88)
  | 5 => (0x9d5a1,0x4f4f5d8cb39eb947f08e3d4a04ba0)
  | 6 => (0x5049505,0x6f518f16d8f09036d0af6e99813929396a818322b00a74)
  | 7 => (0x5560e3a2f,0x391cdbbabd7e0b8b6982c54f401d5d30649335936959f8b20e1fc0f89504882cc5b06)
  | 8 => (0xad1fbf361c7,0x2ae302447c0e15cb58a972cbc0f077b594e46e21680ddd6a68134cc1c7d26d27da61784f48f76369b832d4ba7f329d7b36)
  | 9 => (0x2c3cc47c11c525,0x23f97819174abb7dc31512d0fdf872311a02644c133ab527b3887f16ccfe2e5c27d73b98d03ff57b15b1e60390a44da0a083b517f5d6d6492f98c8e9206327d314a564)
  | 10 => (0x1652bc31a93d5433d,0xdb22e59d6c9668599160315709cdf031e475b9b31777cc349fc534657110943cfab4efc46b126c6cf58872422c39b7327010b389d3032b8b557e0b99b0e87bb7f9e6ee750a51694de13701d9ddd7bf5dccbfa93deb9c0101c)
  | _ => (1,0)

def test34 (d : ℕ) := coded 33 d 1+1=(pair34 d).1 ∧ coded 33 d (pair34 d).1=(pair34 d).2
instance : DecidablePred test34 := by intro d;unfold test34;infer_instance

theorem valid34d3 : test34 3 := by
  simp only [test34,coded,gatherEq]
  decide +kernel
theorem valid34d4 : test34 4 := by
  simp only [test34,coded,gatherEq]
  decide +kernel
theorem valid34d5 : test34 5 := by
  simp only [test34,coded,gatherEq]
  decide +kernel
theorem valid34d6 : test34 6 := by
  simp only [test34,coded,gatherEq]
  decide +kernel
theorem valid34d7 : test34 7 := by
  simp only [test34,coded,gatherEq]
  decide +kernel
theorem valid34d8 : test34 8 := by
  simp only [test34,coded,gatherEq]
  decide +kernel
theorem valid34d9 : test34 9 := by
  simp only [test34,coded,gatherEq]
  decide +kernel
theorem valid34d10 : test34 10 := by
  simp only [test34,coded,gatherEq]
  decide +kernel
theorem valid34 (d : ℕ) (l : 3≤d) (u : d≤10) : test34 d := by
  interval_cases d
  · exact valid34d3
  · exact valid34d4
  · exact valid34d5
  · exact valid34d6
  · exact valid34d7
  · exact valid34d8
  · exact valid34d9
  · exact valid34d10
#print axioms valid34

def pair35 : ℕ → ℕ × ℕ
  | 3 => (0x3cb,0x6d377c6a92)
  | 4 => (0x109db,0x9e2f724ce4fe5aa4cc42)
  | 5 => (0xa9ee5d,0xb46c5e91456cba01dff6e9f6021d804b2ec)
  | 6 => (0xb86b391b,0xd115d6d0d9cd7b82844b869e26c07fdbf0e31a13f1992edcba7a04a)
  | 7 => (0x19982f6f011,0x15ae36526ac6ea76de47d48a6beb6505ebdd4571bc1e047019daa7dc48a151f2023593a56a266262d0)
  | 8 => (0x6b81382e8bbad,0xd581a7408f5402db0301472860b0a178f3c893e3a3345f02eef677bb664c5a080a6d8b4295ffb1ee3bc90271cdaf53fe9f57151d3cba53feac)
  | 9 => (0x386c2467a662365f,0x244187841b2807e5d5f1bb85d6f525466d50401293d58a99a3e740f5db75862933016a8e2efe185a3dee285b0977717b68095f7930606a04120d46299a8e27e8ecd7bddd1af49c9f74589a0181e)
  | _ => (1,0)

def test35 (d : ℕ) := coded 34 d 1+1=(pair35 d).1 ∧ coded 34 d (pair35 d).1=(pair35 d).2
instance : DecidablePred test35 := by intro d;unfold test35;infer_instance

theorem valid35d3 : test35 3 := by
  simp only [test35,coded,gatherEq]
  decide +kernel
theorem valid35d4 : test35 4 := by
  simp only [test35,coded,gatherEq]
  decide +kernel
theorem valid35d5 : test35 5 := by
  simp only [test35,coded,gatherEq]
  decide +kernel
theorem valid35d6 : test35 6 := by
  simp only [test35,coded,gatherEq]
  decide +kernel
theorem valid35d7 : test35 7 := by
  simp only [test35,coded,gatherEq]
  decide +kernel
theorem valid35d8 : test35 8 := by
  simp only [test35,coded,gatherEq]
  decide +kernel
theorem valid35d9 : test35 9 := by
  simp only [test35,coded,gatherEq]
  decide +kernel
theorem valid35 (d : ℕ) (l : 3≤d) (u : d≤9) : test35 d := by
  interval_cases d
  · exact valid35d3
  · exact valid35d4
  · exact valid35d5
  · exact valid35d6
  · exact valid35d7
  · exact valid35d8
  · exact valid35d9
#print axioms valid35

def pair36 : ℕ → ℕ × ℕ
  | 3 => (0x166f,0x2c1ac63db669e)
  | 4 => (0xc1a1f,0x2c837c592fd4e87780db1e10e)
  | 5 => (0xf7eed59,0x951c64c745165e59434e258cb48486c582ace52a98)
  | 6 => (0x2169cb86f3,0x792da76ba2439acfa8f7490fcf16df92d67a4ca7680e563bc5cb7ca1ac97c8dd2)
  | 7 => (0x94351b6de0dd,0x241c2396092578890a076195d9e5c40e96164d1a59b8100c143fa45a73a48982319c5bef273f2b8930f7494e79a227c)
  | 8 => (0x4d87d8a0748bd0d,0xf9f99e2daa98269601fa94ab9f773ebf6e84a0291ed16d6837aaaaedbc32943531f56f5f534ac1defa89d6ecafa3bfe4b72177e61a0bde7ecbd8964160c7a5d350c)
  | _ => (1,0)

def test36 (d : ℕ) := coded 35 d 1+1=(pair36 d).1 ∧ coded 35 d (pair36 d).1=(pair36 d).2
instance : DecidablePred test36 := by intro d;unfold test36;infer_instance

theorem valid36d3 : test36 3 := by
  simp only [test36,coded,gatherEq]
  decide +kernel
theorem valid36d4 : test36 4 := by
  simp only [test36,coded,gatherEq]
  decide +kernel
theorem valid36d5 : test36 5 := by
  simp only [test36,coded,gatherEq]
  decide +kernel
theorem valid36d6 : test36 6 := by
  simp only [test36,coded,gatherEq]
  decide +kernel
theorem valid36d7 : test36 7 := by
  simp only [test36,coded,gatherEq]
  decide +kernel
theorem valid36d8 : test36 8 := by
  simp only [test36,coded,gatherEq]
  decide +kernel
theorem valid36 (d : ℕ) (l : 3≤d) (u : d≤8) : test36 d := by
  interval_cases d
  · exact valid36d3
  · exact valid36d4
  · exact valid36d5
  · exact valid36d6
  · exact valid36d7
  · exact valid36d8
#print axioms valid36

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Moments
