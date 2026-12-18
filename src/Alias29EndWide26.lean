import Alias29EndTails
import Alias29EndBundle47
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 700000000
def row26 : Book := bankEnd143
theorem rowOk26 : row26.valid := okEnd143
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack26z0 : Memo := (.fork 833 (.put 0 26 0 (0x1a35b75eef68edbcb413c3c298da9042ad9b7026b9a6a50608d8f8cee027d588109ea335fea80ca7913a4eac949b41f69a11ab24cc63c9e90))
(.fork 834 (.put 0 26 1 (0xc30ed3d876ef9f14fa852bab9b7f7d6b183180e291e4643fded128e061cf96de872162c6c321d21e9df06c26e6ba0163b3d3d54dcc08f50f465a0))
(.put 0 26 2 (0x5379fb6dd858582258488b6a10d97bf28f2894c2b2edc6cd818f0cdafa2996ede14880917b099d899af43cfc1a5b0d65995eddd892ab2fafa7f867fe70))))
theorem passBack26z0 : memoBack26z0.test (stageB row26 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack26z1 : Memo := (.fork 1857 (.put 1 26 0 (-0x1a35b75eef68edbcb413c3c298da9042ad9b7026b9a6a50608d8f8cee027d588109ea335fea80ca7913a4eac949b41f69a11ab24cc63c9e90))
(.fork 1858 (.put 1 26 1 (-0xb619a56097b34f0c5fbe2633b6cdef79213d58406cbbf14a1311645e9b1de55d7269f536616bdd5d063408a1b481ff97394879216abcdf8d054a0))
(.put 1 26 2 (-0x469f1c013d65151576449c08ad37740cc8eef2eedd55dda8d28aa40f7f44c9a2e8b8f4817864bfe153e3150ea9b868af29213fdbd3ca044e75a81d0a70))))
theorem passBack26z1 : memoBack26z1.test (stageB row26 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack26z2 : Memo := (.fork 2881 (.put 2 26 0 (0x1a35b75eef68edbcb413c3c298da9042ad9b7026b9a6a50608d8f8cee027d588109ea335fea80ca7913a4eac949b41f69a11ab24cc63c9e90))
(.fork 2882 (.put 2 26 1 (0xa92476e8b876ff03c4f720bbd21c61872a492f9e47937e5447519fdcd46c33dc5db287a5ffb5e89b6e77a51c8249fdcabebd1cf50970ca0ac43a0))
(.put 2 26 2 (0x3a913b6dc6db7a32bc614d3bcc556d1ea0aa33c5dcedce6ed8179b16d17963821c432654cbe9b2d32b846f7faa4a3e052dce52974b041e998a01213670))))
theorem passBack26z2 : memoBack26z2.test (stageB row26 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack26z3 : Memo := (.fork 3905 (.put 3 26 0 (-0x1a35b75eef68edbcb413c3c298da9042ad9b7026b9a6a50608d8f8cee027d588109ea335fea80ca7913a4eac949b41f69a11ab24cc63c9e90))
(.fork 3906 (.put 3 26 1 (-0x9c2f4870d93aaefb2a301b43ed6ad395335506fc226b0b5e7b91db5b0dba825b48fb1a159dfff3d9d6bb41975011fbfe4431c0c8a824b488832a0))
(.put 3 26 2 (-0x2f5059b374bb877a2a9e9f036e336728165a5747b1b5991f9235f1f0f0c7648b7be7160b7598765f21d84c4f1c108d67a766160af8597e90e503748270))))
theorem passBack26z3 : memoBack26z3.test (stageB row26 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack26z4 : Memo := (.fork 4929 (.put 4 26 0 (0x1a35b75eef68edbcb413c3c298da9042ad9b7026b9a6a50608d8f8cee027d588109ea335fea80ca7913a4eac949b41f69a11ab24cc63c9e90))
(.fork 4930 (.put 4 26 1 (0x8f3a19f8f9fe5ef28f6915cc08b945a33c60de59fd429868afd216d94708d0da3443ac853c49ff183efede121dd9fa31c9a6649c46d89f06421a0))
(.put 4 26 2 (0x24dc76d247053cebc0fc915f92d1622929ff5d745bad3dbb00e5a89ddd2eccbf07a4c3a575710a8536deab7cff0b56d695e88a36dbca243486af16ee70))))
theorem passBack26z4 : memoBack26z4.test (stageB row26 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 700000000
theorem universal26x0 (L : Book) (ok : L.valid) :
    memoBack26z0.test (stageB L tailFn)=true := by
  rw [backSwap L row26 ok rowOk26]
  exact passBack26z0
theorem universal26x1 (L : Book) (ok : L.valid) :
    memoBack26z1.test (stageB L tailFn)=true := by
  rw [backSwap L row26 ok rowOk26]
  exact passBack26z1
theorem universal26x2 (L : Book) (ok : L.valid) :
    memoBack26z2.test (stageB L tailFn)=true := by
  rw [backSwap L row26 ok rowOk26]
  exact passBack26z2
theorem universal26x3 (L : Book) (ok : L.valid) :
    memoBack26z3.test (stageB L tailFn)=true := by
  rw [backSwap L row26 ok rowOk26]
  exact passBack26z3
theorem universal26x4 (L : Book) (ok : L.valid) :
    memoBack26z4.test (stageB L tailFn)=true := by
  rw [backSwap L row26 ok rowOk26]
  exact passBack26z4

end Alias29.FastEnd

end
