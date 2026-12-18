import Alias29EndTails
import Alias29EndBundle48
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 700000000
def row27 : Book := bankEnd144
theorem rowOk27 : row27.valid := okEnd144
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack27z0 : Memo := (.fork 865 (.put 0 27 0 (0xe946f82beddeb2212e4ac3c171487f0b712fa0e01c4be2341387eabc8d7dafe0dbecb4e1661ae57aeef63c7264a23d2f251b2be610314b2102f0))
(.put 0 27 1 (0x6ae5541995f119674139a092caf39bb605f9a8972b9c4df9efaa0ee0c0051e16e0582a6a9e02a67e74e65d05ce44f4e3225f8a4d981795c15fa82fb60)))
theorem passBack27z0 : memoBack27z0.test (stageB row27 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack27z1 : Memo := (.fork 1889 (.put 1 27 0 (-0xe946f82beddeb2212e4ac3c171487f0b712fa0e01c4be2341387eabc8d7dafe0dbecb4e1661ae57aeef63c7264a23d2f251b2be610314b2102f0))
(.put 1 27 1 (-0x63b011b8827482d838c2732c55ca8541147756d79edc79b9a1bb90c0f289e6e2a6ac8707d311fbbd3b7a2341a966ed8d2873065f59417fd61787f3460)))
theorem passBack27z1 : memoBack27z1.test (stageB row27 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack27z2 : Memo := (.fork 2913 (.put 2 27 0 (0xe946f82beddeb2212e4ac3c171487f0b712fa0e01c4be2341387eabc8d7dafe0dbecb4e1661ae57aeef63c7264a23d2f251b2be610314b2102f0))
(.put 2 27 1 (0x5c7acf576ef7ec49304b45c5e0a16ecc22f50518121ca57953cd12a1250eafae6d00e3a5082150fc020de97d8488e6372e8682711a6b69eacf67b6d60)))
theorem passBack27z2 : memoBack27z2.test (stageB row27 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack27z3 : Memo := (.fork 3937 (.put 3 27 0 (-0xe946f82beddeb2212e4ac3c171487f0b712fa0e01c4be2341387eabc8d7dafe0dbecb4e1661ae57aeef63c7264a23d2f251b2be610314b2102f0))
(.put 3 27 1 (-0x55458cf65b7b55ba27d4185f6b7858573172b358855cd13905de94815793787a335540423d30a63ac8a1afb95faadee13499fe82db9553ff87477a660)))
theorem passBack27z3 : memoBack27z3.test (stageB row27 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack27z4 : Memo := (.fork 4961 (.put 4 27 0 (0xe946f82beddeb2212e4ac3c171487f0b712fa0e01c4be2341387eabc8d7dafe0dbecb4e1661ae57aeef63c7264a23d2f251b2be610314b2102f0))
(.put 4 27 1 (0x4e104a9547febf2b1f5ceaf8f64f41e23ff06198f89cfcf8b7f016618a184145f9a99cdf723ffb798f3575f53accd78b3aad7a949cbf3e143f273df60)))
theorem passBack27z4 : memoBack27z4.test (stageB row27 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 700000000
theorem universal27x0 (L : Book) (ok : L.valid) :
    memoBack27z0.test (stageB L tailFn)=true := by
  rw [backSwap L row27 ok rowOk27]
  exact passBack27z0
theorem universal27x1 (L : Book) (ok : L.valid) :
    memoBack27z1.test (stageB L tailFn)=true := by
  rw [backSwap L row27 ok rowOk27]
  exact passBack27z1
theorem universal27x2 (L : Book) (ok : L.valid) :
    memoBack27z2.test (stageB L tailFn)=true := by
  rw [backSwap L row27 ok rowOk27]
  exact passBack27z2
theorem universal27x3 (L : Book) (ok : L.valid) :
    memoBack27z3.test (stageB L tailFn)=true := by
  rw [backSwap L row27 ok rowOk27]
  exact passBack27z3
theorem universal27x4 (L : Book) (ok : L.valid) :
    memoBack27z4.test (stageB L tailFn)=true := by
  rw [backSwap L row27 ok rowOk27]
  exact passBack27z4

end Alias29.FastEnd

end
