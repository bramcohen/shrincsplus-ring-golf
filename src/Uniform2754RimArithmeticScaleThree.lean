import Uniform2754RimArithmeticScaleOne
import Uniform2754RimArithmeticScaleTiny
import Uniform2754RimArithmeticScaleDuo
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
private def initialThree : Cache :=
  ⟨fun v i j =>
    if j=1 ∧ i≤77 ∧ v=(0,0) then oneGuardValues[i]?.getD 0
    else if j=1 ∧ i≤77 ∧ v=(0,1) then sideGuardValues[i]?.getD 0
    else if j=1 ∧ i≤77 ∧ v=(1,0) then sideGuardValues[i]?.getD 0
    else if j=2 ∧ i≤76 ∧ v=(0,0) then twoGuardValues[i]?.getD 0
    else mixedCache.val v i j,by
    funext v i j
    split
    · next z => rw [z.1,z.2.2,oneGuard_eq i z.2.1]
    split
    · next z => rw [z.1,z.2.2,leftGuard_eq i z.2.1]
    split
    · next z => rw [z.1,z.2.2,rightGuard_eq i z.2.1]
    split
    · next z => rw [z.1,z.2.2,twoGuard_eq i z.2.1]
    rw [mixedCache.property]⟩

private def cacheThree (b : Cache) (u : Cut) (c h : ℕ) (n : ℤ)
    (e : fastGuardTable u c h = n) : Cache :=
  ⟨fun v i j => if v = u ∧ i = c ∧ j = h then n else b.val v i j,by
    funext v i j
    split
    · next z =>
      rw [z.1,z.2.1,z.2.2,←e,fastGuardTable_eq]
    · rw [b.property]⟩
private def g0003 : ℤ := 0xb1c5f264350fd8399c72ae06a80166cbd1eeca104af910804d051282332f7a283f616f841dac453ee9da2e547e305e72a6b85f2939a844d7fa51fd0109c9ea8faaaf44cdfbc7d1f536acfca527af2f3400000000000000000000000000000000000000
private theorem g0003_eq : fastGuardTable (0, 0) 0 3 = g0003 := by decide +kernel
private def g0112 : ℤ := 0x3838f4324f2c0e57385fb254a2176ca1f29b53660768ae1a00a8c26ee909226e67457a0e63a501428aa9436f8f5483db3c356f631a595965b7e31eb7aac93803501a41ce54b888d3ba102ccb072a169180000000000000000000000000000000000000
private theorem g0112_eq : fastGuardTable (0, 1) 1 2 = g0112 := by decide +kernel
private def g0103 : ℤ := 0x542f9aaa88a16ea3402804863e56deff880b4ed5f484bb842f42d2451530f1332c3a30f411530b381d9117923d3b5c239082a89c013825237156b393a1697da54988eb47d5278e5be908cd5fb9a7df4800000000000000000000000000000000000000
private theorem g0103_eq : fastGuardTable (0, 1) 0 3 = g0103 := by decide +kernel
private def g0221 : ℤ := 0x13bf3aea41db94abaed7d79194894e112b985dd6247f22bd0e21f85cbd08296ab121c585c5df79a3b45309760d930dcdab69ae643885298a6ac61ca42b359e6563f1053e639f82608464aae2c22470c300000000000000000000000000000000000000
private theorem g0221_eq : fastGuardTable (0, 2) 2 1 = g0221 := by decide +kernel
private def g0212 : ℤ := 0x21e1dc959dbcc9b4654a2d9aa9ccca6fd189d948d42e4ede549f98661174d125a3482c0591651a2a304771d79ad7571819a563bd75debf772cc3c3d2a40b441797feba85e8bea0fe98ba1e6eb2f9a6a280000000000000000000000000000000000000
private theorem g0212_eq : fastGuardTable (0, 2) 1 2 = g0212 := by decide +kernel
private def g0203 : ℤ := 0x0
private theorem g0203_eq : fastGuardTable (0, 2) 0 3 = g0203 := by decide +kernel
private def g1012 : ℤ := 0x3838f4324f2c0e57385fb254a2176ca1f29b53660768ae1a00a8c26ee909226e67457a0e63a501428aa9436f8f5483db3c356f631a595965b7e31eb7aac93803501a41ce54b888d3ba102ccb072a169180000000000000000000000000000000000000
private theorem g1012_eq : fastGuardTable (1, 0) 1 2 = g1012 := by decide +kernel
private def g1003 : ℤ := 0x542f9aaa88a16ea3402804863e56deff880b4ed5f484bb842f42d2451530f1332c3a30f411530b381d9117923d3b5c239082a89c013825237156b393a1697da54988eb47d5278e5be908cd5fb9a7df4800000000000000000000000000000000000000
private theorem g1003_eq : fastGuardTable (1, 0) 0 3 = g1003 := by decide +kernel
private def g1121 : ℤ := 0x12fa88421e77e3ba7f0c7e6aa488af6d5f9f87025413c7a2e64cd95cf3060229edff757880738914ce2582e1632a912d499aa7f6530db3049894a9350845d4a42cfb8c6591dd3e542bbe78f93094b0de00000000000000000000000000000000000000
private theorem g1121_eq : fastGuardTable (1, 1) 2 1 = g1121 := by decide +kernel
private def g1112 : ℤ := 0x2042cbe38a54dedd2e46a5254f6eb6cb4b5ede4ac44822040cfdf1522ff088ffe46cf17339a293b8f2a565dc053d80ccbede15fd66c4eaacff6d5bed3fd7bcc6090c9f0357923be2f47cff766601bbfc00000000000000000000000000000000000000
private theorem g1112_eq : fastGuardTable (1, 1) 1 2 = g1112 := by decide +kernel
private def g1103 : ℤ := 0x33643905f3073f263016f9deba9b5f8938e708928bd3f02997a3c71686e8d1fe0030af448ee4ff6c9d14572b8438ddbef3cc0e881f7b16d1842416eac6ce9ec2321bafab93d890f2c126a4117dafed8000000000000000000000000000000000000000
private theorem g1103_eq : fastGuardTable (1, 1) 0 3 = g1103 := by decide +kernel
private def g1221 : ℤ := 0xd5ccfc84328cee742fdb44f6eeec216eea05762635f883514ddd47dc7178bd629cf5c274fc335cb885001de0de4f68b4b24a7376be0c479bd91d9075f9f4905d274e45f781921dc0b09d125f2766d8080000000000000000000000000000000000000
private theorem g1221_eq : fastGuardTable (1, 2) 2 1 = g1221 := by decide +kernel
private def g1212 : ℤ := 0xfc9c55f20163882c1952556fcfa2eb1b2c16f29b9df0cc575fb6e5e6cbc8856c242c3c517578a8f3dd5c3e22de2a9df060ea9c6b0090469080c84d1c28a83145c1e0032afba253457cc5d5cf22d6a6900000000000000000000000000000000000000
private theorem g1212_eq : fastGuardTable (1, 2) 1 2 = g1212 := by decide +kernel
private def g1203 : ℤ := 0x0
private theorem g1203_eq : fastGuardTable (1, 2) 0 3 = g1203 := by decide +kernel
private def g2021 : ℤ := 0x13bf3aea41db94abaed7d79194894e112b985dd6247f22bd0e21f85cbd08296ab121c585c5df79a3b45309760d930dcdab69ae643885298a6ac61ca42b359e6563f1053e639f82608464aae2c22470c300000000000000000000000000000000000000
private theorem g2021_eq : fastGuardTable (2, 0) 2 1 = g2021 := by decide +kernel
private def g2012 : ℤ := 0x21e1dc959dbcc9b4654a2d9aa9ccca6fd189d948d42e4ede549f98661174d125a3482c0591651a2a304771d79ad7571819a563bd75debf772cc3c3d2a40b441797feba85e8bea0fe98ba1e6eb2f9a6a280000000000000000000000000000000000000
private theorem g2012_eq : fastGuardTable (2, 0) 1 2 = g2012 := by decide +kernel
private def g2003 : ℤ := 0x0
private theorem g2003_eq : fastGuardTable (2, 0) 0 3 = g2003 := by decide +kernel
private def g2121 : ℤ := 0xd5ccfc84328cee742fdb44f6eeec216eea05762635f883514ddd47dc7178bd629cf5c274fc335cb885001de0de4f68b4b24a7376be0c479bd91d9075f9f4905d274e45f781921dc0b09d125f2766d8080000000000000000000000000000000000000
private theorem g2121_eq : fastGuardTable (2, 1) 2 1 = g2121 := by decide +kernel
private def g2112 : ℤ := 0xfc9c55f20163882c1952556fcfa2eb1b2c16f29b9df0cc575fb6e5e6cbc8856c242c3c517578a8f3dd5c3e22de2a9df060ea9c6b0090469080c84d1c28a83145c1e0032afba253457cc5d5cf22d6a6900000000000000000000000000000000000000
private theorem g2112_eq : fastGuardTable (2, 1) 1 2 = g2112 := by decide +kernel
private def g2103 : ℤ := 0x0
private theorem g2103_eq : fastGuardTable (2, 1) 0 3 = g2103 := by decide +kernel
private def g2221 : ℤ := 0x7bf174e67d9ba1406eeea343954d4c07da127c272ab48c7436ecf9e9b291582659f42d61f12e282427a80dab89f5be94caea67884b3d5eee28f08d9b6f8bd6777ee3c595e550563ea552952b4582a2300000000000000000000000000000000000000
private theorem g2221_eq : fastGuardTable (2, 2) 2 1 = g2221 := by decide +kernel
private def g2212 : ℤ := 0x2619ca0390cd87b60af8debaf893c99448240e1c2ccb7abe71e0e58774f7a18818170de1caef2964394d3a3ed958d4322b6950f0dd51c8a568be50aa65dd10a5c146061cc6de4524591746cf5fafd3e00000000000000000000000000000000000000
private theorem g2212_eq : fastGuardTable (2, 2) 1 2 = g2212 := by decide +kernel
private def g2203 : ℤ := 0x0
private theorem g2203_eq : fastGuardTable (2, 2) 0 3 = g2203 := by decide +kernel
def threeCache : Cache :=
  (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree initialThree
   (0, 0) 0 3 g0003 g0003_eq)
   (0, 1) 1 2 g0112 g0112_eq)
   (0, 1) 0 3 g0103 g0103_eq)
   (0, 2) 2 1 g0221 g0221_eq)
   (0, 2) 1 2 g0212 g0212_eq)
   (0, 2) 0 3 g0203 g0203_eq)
   (1, 0) 1 2 g1012 g1012_eq)
   (1, 0) 0 3 g1003 g1003_eq)
   (1, 1) 2 1 g1121 g1121_eq)
   (1, 1) 1 2 g1112 g1112_eq)
   (1, 1) 0 3 g1103 g1103_eq)
   (1, 2) 2 1 g1221 g1221_eq)
   (1, 2) 1 2 g1212 g1212_eq)
   (1, 2) 0 3 g1203 g1203_eq)
   (2, 0) 2 1 g2021 g2021_eq)
   (2, 0) 1 2 g2012 g2012_eq)
   (2, 0) 0 3 g2003 g2003_eq)
   (2, 1) 2 1 g2121 g2121_eq)
   (2, 1) 1 2 g2112 g2112_eq)
   (2, 1) 0 3 g2103 g2103_eq)
   (2, 2) 2 1 g2221 g2221_eq)
   (2, 2) 1 2 g2212 g2212_eq)
   (2, 2) 0 3 g2203 g2203_eq)
#print axioms threeCache
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
