import Uniform2754RimArithmeticScaleThree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

private def addFour (b : Cache) (u : Cut) (c h : ℕ) (n : ℤ)
    (e : fastGuardTable u c h = n) : Cache :=
  ⟨fun v i j => if v = u ∧ i = c ∧ j = h then n else b.val v i j,by
    funext v i j
    split
    · next z =>
      rw [z.1,z.2.1,z.2.2,←e,fastGuardTable_eq]
    · rw [b.property]⟩

private def g0031 : ℤ := 0x3cb068958f572636fa66755ea93d2b0a671ce99df4b33952005731663d31fb0efba87571d80cc87345e56aac8a94c7757fed9d6afcb499c227111fd061182b7b89adf2ec5edc4f958e10aea3365b0a3ec0000000000000000000000000000000000000
private theorem g0031_eq : fastGuardTable (0, 0) 3 1 = g0031 := by decide +kernel
private def g0022 : ℤ := 0xeb64f999f8d58d2622310fdf6bc5a41737af91a70b51dd31546024f389d965e03c42df3b077cd92e301f96a76a3f5c248df049a0f6c5cd0a4a361fc293bebf50eaa53d07c8723b0c84a49bb81b0e860540000000000000000000000000000000000000
private theorem g0022_eq : fastGuardTable (0, 0) 2 2 = g0022 := by decide +kernel
private def g0013 : ℤ := 0x332b0eb1c80e1744787f98cc8886e42f078310a79d2bae5dbf4045206344757e0d4ac2a7871e3d254bc24ad54c14313614ec34bfb5ce40a60d7d213d1db26b8a847cb5b8b7829e56167f66a33120b209fc0000000000000000000000000000000000000
private theorem g0013_eq : fastGuardTable (0, 0) 1 3 = g0013 := by decide +kernel
private def g0004 : ℤ := 0x97c9d235163dfb38775b614e636dae5fb4b380b46c91ac939f6d02495634ce201206ee6f3bb7b7736d4714b0bf9f34aa2cda5b862edae8100889284dc22e4e551461a86954e537a9e5013b1e5e32bb7d800000000000000000000000000000000000000
private theorem g0004_eq : fastGuardTable (0, 0) 0 4 = g0004 := by decide +kernel
private def g0131 : ℤ := 0x30c3a33da5c11e713f1e09da2b4fe37512fe1f78558b0fdff67355185436da8848cad21710c2cc1b920c9fb92ff256a052056eee1285ec288a90cc48ea510768621c7ab423fb7bf2c303ca4da519b42d20000000000000000000000000000000000000
private theorem g0131_eq : fastGuardTable (0, 1) 3 1 = g0131 := by decide +kernel
private def g0122 : ℤ := 0x97f6e1ddeb8053f50b1f12325fda14b763964334399fc269d7383abd778d446b2d53b764a2bb5acc840dfc8e72ecc397f5604f22ebc0ca3bcdc281f45179e733f19a15439fb0420041a7ef4a3201f80c20000000000000000000000000000000000000
private theorem g0122_eq : fastGuardTable (0, 1) 2 2 = g0122 := by decide +kernel
private def g0113 : ℤ := 0x1a4f1b14565e120e87dd80e78269f666ca2a627ec2f091aab89f2f2d20d037e5071de0aa1202dc3a0a07f6094287d3aafd97311771ee1faef79ec95be5408438c4c8ce4aafa46c6b5c445ae7bfe9992cee0000000000000000000000000000000000000
private theorem g0113_eq : fastGuardTable (0, 1) 1 3 = g0113 := by decide +kernel
private def g0104 : ℤ := 0x3b3a56c39156bf5795160deb430fe967b19f362b9086f3579eb381a1c7d96d261fae3ef7369fcef46dab219e222c2101e1124d95f172809400bf3e453328c1343933bfc7d5fffab1c5f898090df5fcc6000000000000000000000000000000000000000
private theorem g0104_eq : fastGuardTable (0, 1) 0 4 = g0104 := by decide +kernel
private def g0231 : ℤ := 0x2537a56d351e90bca9bddd6e4b4685ea8790d20d8e42a38108faa35ed29fbd3352f588c0c7d83f215cea438a1072ba44ec4fe2450a90b2f07d6c43e1be7e1ccd10337e0480955805f239018f4a89ff57c0000000000000000000000000000000000000
private theorem g0231_eq : fastGuardTable (0, 2) 3 1 = g0231 := by decide +kernel
private def g0222 : ℤ := 0x5837fe3cc55e26f3b7394bbd9e03f614ed4d5ef634cc76148fa27f1369595daab78c84248f61e7220a031b543bfa4ae746e2d22acce16ffb93011fe796f1974e21c0532bcde923c27a1f8f62cf4170a1e0000000000000000000000000000000000000
private theorem g0222_eq : fastGuardTable (0, 2) 2 2 = g0222 := by decide +kernel
private def g0213 : ℤ := 0xa70e823a32a2ede9a99493fb0042281de2c907d20b16dc6382abff4f9a0b9f15d2fa63dbc66a8201b5bef66d11f87bec688b44670534d6fb2e4f35e30c6c4a4ceb376f199fd27656192397c1a6bc6840e0000000000000000000000000000000000000
private theorem g0213_eq : fastGuardTable (0, 2) 1 3 = g0213 := by decide +kernel
private def g0204 : ℤ := 0x0
private theorem g0204_eq : fastGuardTable (0, 2) 0 4 = g0204 := by decide +kernel
private def g1031 : ℤ := 0x30c3a33da5c11e713f1e09da2b4fe37512fe1f78558b0fdff67355185436da8848cad21710c2cc1b920c9fb92ff256a052056eee1285ec288a90cc48ea510768621c7ab423fb7bf2c303ca4da519b42d20000000000000000000000000000000000000
private theorem g1031_eq : fastGuardTable (1, 0) 3 1 = g1031 := by decide +kernel
private def g1022 : ℤ := 0x97f6e1ddeb8053f50b1f12325fda14b763964334399fc269d7383abd778d446b2d53b764a2bb5acc840dfc8e72ecc397f5604f22ebc0ca3bcdc281f45179e733f19a15439fb0420041a7ef4a3201f80c20000000000000000000000000000000000000
private theorem g1022_eq : fastGuardTable (1, 0) 2 2 = g1022 := by decide +kernel
private def g1013 : ℤ := 0x1a4f1b14565e120e87dd80e78269f666ca2a627ec2f091aab89f2f2d20d037e5071de0aa1202dc3a0a07f6094287d3aafd97311771ee1faef79ec95be5408438c4c8ce4aafa46c6b5c445ae7bfe9992cee0000000000000000000000000000000000000
private theorem g1013_eq : fastGuardTable (1, 0) 1 3 = g1013 := by decide +kernel
private def g1004 : ℤ := 0x3b3a56c39156bf5795160deb430fe967b19f362b9086f3579eb381a1c7d96d261fae3ef7369fcef46dab219e222c2101e1124d95f172809400bf3e453328c1343933bfc7d5fffab1c5f898090df5fcc6000000000000000000000000000000000000000
private theorem g1004_eq : fastGuardTable (1, 0) 0 4 = g1004 := by decide +kernel
private def g1131 : ℤ := 0x24d6dde5bc2b16ab83d59e55ad629bdfbedf5552b662e66dec8f78ca6b3bba0195ed2ebc4978cfc3de33d4c5d54fe5cb241d407128573e8eee1078c17389e3553a8b027be91aa84ff7f6e5f813d85e1b80000000000000000000000000000000000000
private theorem g1131_eq : fastGuardTable (1, 1) 3 1 = g1131 := by decide +kernel
private def g1122 : ℤ := 0x57850f54eb136247f832fd8afbac7c9c5c5d4edb89b5f403baf2a122d8c9624feb8f2841a6d3b0571e3d6f6af5597e37e6899cd0d6ee8788b1d1eb3dd212a8a9c4429eab4f96d647dd76310d462f70b900000000000000000000000000000000000000
private theorem g1122_eq : fastGuardTable (1, 1) 2 2 = g1122 := by decide +kernel
private def g1113 : ℤ := 0xbefc8f8737b6239dca26d9dff9396b8a80e619c99ee24daeb423eedc0192c626a1d8bec40c3ee8906c8fdf0f7c48400bd17aa9f7e9beb2ff1691d6e2bf6e257bade134448b7facc4c4b141852a82120800000000000000000000000000000000000000
private theorem g1113_eq : fastGuardTable (1, 1) 1 3 = g1113 := by decide +kernel
private def g1104 : ℤ := 0x196d45bee99bc057165d199431d26ed6cf494d88837db1b6c8bcf0f6ea07e7d9c99e0361b28a6a5d688b18afb7d40e0513def024226e25ec8c607f56fe964b52aa5fa62886a9a54f7a516afd5d6fef38000000000000000000000000000000000000000
private theorem g1104_eq : fastGuardTable (1, 1) 0 4 = g1104 := by decide +kernel
private def g1231 : ℤ := 0x194ae0154b8888f6ee7571e9cd593e55337207e7ef1a7a0eff16c710e9a49caca017e566008e42c9a9117896b5d0496fbe67b3c820620556e0ebf05a47b6f8b9e8a205cc45b48463272c1d39b948a94620000000000000000000000000000000000000
private theorem g1231_eq : fastGuardTable (1, 2) 3 1 = g1231 := by decide +kernel
private def g1222 : ℤ := 0x2903659bb33f131cad4f15cd470a2e5cca25bf6d087216a6673cdd651f82b0bec1fc843166fa092509cd958633e60b06c9976a6737dc634509e11596aff1e2f4d230f182c8790417efa87191166416c4c0000000000000000000000000000000000000
private theorem g1222_eq : fastGuardTable (1, 2) 2 2 = g1222 := by decide +kernel
private def g1213 : ℤ := 0x3497683f22ed6b793938f05c29290c47efa86279aff15fa4c8d2cee10cf04490b55ddba1c5a533213f7fa1604aa2e169a2d4d685639496edf3b41e3cf4dad9290cc4c1e60b89c710e7b39e2f44be902880000000000000000000000000000000000000
private theorem g1213_eq : fastGuardTable (1, 2) 1 3 = g1213 := by decide +kernel
private def g1204 : ℤ := 0x0
private theorem g1204_eq : fastGuardTable (1, 2) 0 4 = g1204 := by decide +kernel
private def g2031 : ℤ := 0x2537a56d351e90bca9bddd6e4b4685ea8790d20d8e42a38108faa35ed29fbd3352f588c0c7d83f215cea438a1072ba44ec4fe2450a90b2f07d6c43e1be7e1ccd10337e0480955805f239018f4a89ff57c0000000000000000000000000000000000000
private theorem g2031_eq : fastGuardTable (2, 0) 3 1 = g2031 := by decide +kernel
private def g2022 : ℤ := 0x5837fe3cc55e26f3b7394bbd9e03f614ed4d5ef634cc76148fa27f1369595daab78c84248f61e7220a031b543bfa4ae746e2d22acce16ffb93011fe796f1974e21c0532bcde923c27a1f8f62cf4170a1e0000000000000000000000000000000000000
private theorem g2022_eq : fastGuardTable (2, 0) 2 2 = g2022 := by decide +kernel
private def g2013 : ℤ := 0xa70e823a32a2ede9a99493fb0042281de2c907d20b16dc6382abff4f9a0b9f15d2fa63dbc66a8201b5bef66d11f87bec688b44670534d6fb2e4f35e30c6c4a4ceb376f199fd27656192397c1a6bc6840e0000000000000000000000000000000000000
private theorem g2013_eq : fastGuardTable (2, 0) 1 3 = g2013 := by decide +kernel
private def g2004 : ℤ := 0x0
private theorem g2004_eq : fastGuardTable (2, 0) 0 4 = g2004 := by decide +kernel
private def g2131 : ℤ := 0x194ae0154b8888f6ee7571e9cd593e55337207e7ef1a7a0eff16c710e9a49caca017e566008e42c9a9117896b5d0496fbe67b3c820620556e0ebf05a47b6f8b9e8a205cc45b48463272c1d39b948a94620000000000000000000000000000000000000
private theorem g2131_eq : fastGuardTable (2, 1) 3 1 = g2131 := by decide +kernel
private def g2122 : ℤ := 0x2903659bb33f131cad4f15cd470a2e5cca25bf6d087216a6673cdd651f82b0bec1fc843166fa092509cd958633e60b06c9976a6737dc634509e11596aff1e2f4d230f182c8790417efa87191166416c4c0000000000000000000000000000000000000
private theorem g2122_eq : fastGuardTable (2, 1) 2 2 = g2122 := by decide +kernel
private def g2113 : ℤ := 0x3497683f22ed6b793938f05c29290c47efa86279aff15fa4c8d2cee10cf04490b55ddba1c5a533213f7fa1604aa2e169a2d4d685639496edf3b41e3cf4dad9290cc4c1e60b89c710e7b39e2f44be902880000000000000000000000000000000000000
private theorem g2113_eq : fastGuardTable (2, 1) 1 3 = g2113 := by decide +kernel
private def g2104 : ℤ := 0x0
private theorem g2104_eq : fastGuardTable (2, 1) 0 4 = g2104 := by decide +kernel
private def g2231 : ℤ := 0xdbee244dae5fb425915457ded4fe0caa804ba7d27d20db0119e1557680d7f57aa429c0fb7a3b5cf73ef1c679650ad1458b2271f186ccc1ed3c767f31be40e1e96b9091ca24e60765661547b5eb8f470c0000000000000000000000000000000000000
private theorem g2231_eq : fastGuardTable (2, 2) 3 1 = g2231 := by decide +kernel
private def g2222 : ℤ := 0x9ffea7f4b1e3819704902780511899e33307f836c84cad79a64b8e49c8e2a3263a865cd654626f77a52bd56e3b14fa8460284eea231eadf270e51a2fbc2980ecffbbd0cfe053cafd68504ba4f49111680000000000000000000000000000000000000
private theorem g2222_eq : fastGuardTable (2, 2) 2 2 = g2222 := by decide +kernel
private def g2213 : ℤ := 0x2f8b38bd35e3755a31ec28b738b30a6ef40388f68f5ee5eb56a162dd145a5ab699adceaca41c9534e55315a635f07efc25c2bbf92b0279ad6b2a8e65aafa6828d71f027c479fc04f0f336ce1b6f664700000000000000000000000000000000000000
private theorem g2213_eq : fastGuardTable (2, 2) 1 3 = g2213 := by decide +kernel
private def g2204 : ℤ := 0x0
private theorem g2204_eq : fastGuardTable (2, 2) 0 4 = g2204 := by decide +kernel
def reducedFour : Cache :=
  (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour threeCache
    (0, 0) 3 1 g0031 g0031_eq)
    (0, 0) 2 2 g0022 g0022_eq)
    (0, 0) 1 3 g0013 g0013_eq)
    (0, 0) 0 4 g0004 g0004_eq)
    (0, 1) 3 1 g0131 g0131_eq)
    (0, 1) 2 2 g0122 g0122_eq)
    (0, 1) 1 3 g0113 g0113_eq)
    (0, 1) 0 4 g0104 g0104_eq)
    (0, 2) 3 1 g0231 g0231_eq)
    (0, 2) 2 2 g0222 g0222_eq)
    (0, 2) 1 3 g0213 g0213_eq)
    (0, 2) 0 4 g0204 g0204_eq)
    (1, 0) 3 1 g1031 g1031_eq)
    (1, 0) 2 2 g1022 g1022_eq)
    (1, 0) 1 3 g1013 g1013_eq)
    (1, 0) 0 4 g1004 g1004_eq)
    (1, 1) 3 1 g1131 g1131_eq)
    (1, 1) 2 2 g1122 g1122_eq)
    (1, 1) 1 3 g1113 g1113_eq)
    (1, 1) 0 4 g1104 g1104_eq)
    (1, 2) 3 1 g1231 g1231_eq)
    (1, 2) 2 2 g1222 g1222_eq)
    (1, 2) 1 3 g1213 g1213_eq)
    (1, 2) 0 4 g1204 g1204_eq)
    (2, 0) 3 1 g2031 g2031_eq)
    (2, 0) 2 2 g2022 g2022_eq)
    (2, 0) 1 3 g2013 g2013_eq)
    (2, 0) 0 4 g2004 g2004_eq)
    (2, 1) 3 1 g2131 g2131_eq)
    (2, 1) 2 2 g2122 g2122_eq)
    (2, 1) 1 3 g2113 g2113_eq)
    (2, 1) 0 4 g2104 g2104_eq)
    (2, 2) 3 1 g2231 g2231_eq)
    (2, 2) 2 2 g2222 g2222_eq)
    (2, 2) 1 3 g2213 g2213_eq)
    (2, 2) 0 4 g2204 g2204_eq)
#print axioms reducedFour
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
