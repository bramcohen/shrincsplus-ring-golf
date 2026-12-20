import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,53,27⟩
def factors := Factors.ofNum 4808 7882 5322

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3ef17d3d22a03d00d3ef17d3d22a03d00d3ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨228,65538,0xd5cc7d64be64b2f00d5cd3bc832d0cc90000000000000000000d729a3b33f57f3c00d72c37bf444eace0000000000000000000d749213f9280fd200d75cf1150f4740300d90c4625f98d41a00d504bb065c8f93200d96614603d8bdf400d55c265e16db6a700d9dd5c6400c21c900d5cdbd7e1006efb00db3d3192caac07c00d72dda96d9ec81000db9d0d37de4132100d76911163b60d0500dbb3d62d78d132600d19619c53799a870000000000000000000d7b54f85ab18c0d00d7b606b4bc0d0330000000000000000000d91a76c319bb48e00d91cf1d4ea41ebe0000000000000000000d9375b35da8b72b00d94a6b1df328f5200d7199cc52fe9ac600d5ef83b048fa26a00d777d9b32ac541600d74abf1a0126a0c00d7f4d58ad6e471500d7b68382077429f00d94c57085a798ca00d91e84d2f76657000d9addf31108851500d95615a913e74d900d9a7b592a9e76ad00d34ce8b7d825c76⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨295,65538,0xd72a6c9d03d0f2b000000000000000000000000000000000000d7090a52e80f9ac000000000000000000000000000000000000d3ef96cbb94f48900db29d24591125a000d711ba134a2506d00db434f9f52d812600d7272eb2aaa9bad00db510370e60a6ff00d72b5e39c19f13700db44f573b43d91200d70d49e02c2a83000d9f704da17043f000d521fe3cb7add9a00d5d56528d6b18ea00cdfca7dc4b975df000000000000000000000000000000000000d91b5edb3040a16000000000000000000000000000000000000d7f6c204df78c53000000000000000000000000000000000000d5d17bcbd693b4900d93c683584293cb00d9041d6d4c3261500d957f694a203cee00d9187015d8b840a00d9671de3145f93d00d91c47534fa005500d95b2402ab7590d00d7feeed016a70c600d90c430708cc80f00d71157f044e643800d3dbb615552b97500cfd296ede843667⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨344,69188,0xd949c7df53ed37300d900cf2891c8f2f00d9312d64573ad2d00d7d28051823508800d906794363eb4f400d77b40b87eca7c100d790fcf0c6c431800d5fff63e1ca8a2500d5cba8171544aab00d38282f4bbaf05900d1199b84d0db59e00cb69c0260a52afb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨346,76555,0xd55e25b0e98003600d564db7c0f4f32a00d56943aea9aaba300d3581ce43413ad300d37c4f6632e269400d390ef5435096a200cd0c5afef9582fd00cf629fb5181913a00cfda457033418bf00db7bde893ead8f000d7407f81efdcd6a00db3a2f98883a4b000d7036356607cae700d9d967b316e6d0500d56c4450d7b50ef00d934f69e0be2f9100d39e05c8730426a00d722135172fb32400d111bf8b54051b800cfa3244a466cd2600c72c64066f2d6f900d55decf257c419c00d564a2bd7d9349200d5690af017eed0b00d357d3e50caddd800d37c06670b7c99800d390a6550da39a800cd0b4f3ce7e8dde00cf6219d40f616ac00cfd9bf8f2a89e3100d99a657a0e0cb5a00d74051c9428fb1200d954cdbf253559e00d7033da51f11bfb00d9019918419fa0700d56c0b9245f925600d751fb1b1231f1d00d39dbcc94b9e56f00d53efee93181b3900d1117c9acfa947000cdb1797c490528000c72af5bc902dac5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨505,81745,0xd3204b90313423b00d3259fa7bdc964a0000000000000000000d107fbbd0573afa00d121d9b10b8d8d90000000000000000000c9b6414445d9c5b00cbd39fe8dcab18800d97414533f9ed8c00d5324fc5606b10500d91f96f5d328c5f00d3cde8bd3553d9600d7915fcbdf323ea00d3294f62e02f89c00d5e30ea2f59434c00d132ed8c3dca1f000d39d5638a51d8bc00cd4ebc21a73ef0100cbae0d65f37a69600c373ca136e9a2d10000000000000000000d31fba6ab87308600d3250dda4e865820000000000000000000d1070d0341941ce00d120e80a3371c7a0000000000000000000c9ac40337001a2400cbce7623c46f4a400d793d006117bc6a00d531eb6a8c8fafd00d73983682bf19a400d3cd3bdff672a6500d5b6ef228778d6200d328bd2302541bc00d50977811df1d8100d131fa0a0ef949500d1c8933797f494600cd4c1aa0b808a5e00c9cedf898550e8a00c34892574128bda⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨531,85241,0xcfaf980dce85387000000000000000000000000000000000000cd7c44f6af5931e000000000000000000000000000000000000c779d22f6a5fa2800d7372a96202663400d1f826362fdb7dc00d5cc4a2f725e15e00d16ab4408fad81a00d53062ecb0a654f00cfb640b207830df00d3566e9e6d0e03800cd9c453098b945000d1079f4090f04bc00c95dc04480b21ed00c907c24f34405f700bf7c872061c3e71000000000000000000000000000000000000cfad74a65f915e9000000000000000000000000000000000000cd78d8dbec6d28a000000000000000000000000000000000000c768e488ee369e500d552b03df8b5d6c00d1f6bd2ba9d81dc00d3f77347c507a8300d16972e1d2b65b800d34e119968ed1dd00cfb41abe768b9d500d179feda140988500cd98cad6f9b43a600cf24ecfadbb222400c954b97baad047200c71bfed85c68f5700bf4b8f849038cb1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨505,88134,0xd1fcebfe594e9a400cf72d3590fa12b900d16cdb246faaa0b00cdffa080342ed0b00cfccfc2bd7c373d00cd21968a1606dd900cde607ddcd0b60b00c9e5750034cc0f700cb4c2723dfc7c2c00c5239aad7b362a200c33fe1d092bdbfc00bb29145fd428a06⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨391,91057,0xc9484644269015400c952859866ae61e00c9594085d8bd11500c59f9260d18f65a00c5e437eb1dfdb6600c705aa8a7b991b568bdd91e61809c28b00c11273dd4029cd700c16cb88298a95c300d13ba414d45415500cbf20718651bcef00cfb0f5caf62bb0200cb494944e1d29de00cf01a8bf0467ca600c95dd657817e5a200cbf153db3a5a8fa00c7121389c6cc81400c9236086d2894ab00c1a3f731994e12000c1006122e00714500b7a0863cc24bab600c94aef6a92fb1fb00c9552ebed3196c300c95be9ac45281bb00c5a46c38d06a18800c5e911c31cd869600c70817767b0674d68bdf4d0ab94e474400c117267f7ebd99d00c1716b24d73d28a00d10644b853097c000cbf567efd99ccd800cf69febbe0bbf3400cb4b8f16735d9ed00cdb1162b757451900c9607f7dede964800cba64b35940bc2700c7148075c639dad00c7fa977ca346b3f00c1a8a9d3d7e1de600bfb90d6f0c0200500b7ae61658ce29c0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨470,93298,0xc5875079d33d48800c592d0a0100ebd60000000000000000000c30255035c2deab00c329e2f8fce081a0000000000000000000bb8199f700bcec700bd779411762f69500cd8921f427e767000c93313669e51c9a00cd0746aa899fdbf00c78c37fd2956bca00cb3260539c5d50c00c59ad2636a2cfe500c92706fa9867f5b00c3443e90e82db0100c578e4cd639525a00bf0894d06ef7a7500bd55cd107fb75a700b50b2a9e6f5610f0000000000000000000c597a594f3c48aa00c5a3357b95df7820000000000000000000c311003981969e400c338bff6b664ffc0000000000000000000bbcbd2892e126f200bd987feb69ccc8900d11f693aa74c44500c93dfddd817d31d00cf80f3833a5a8d600c79aa0626bcb1a700cdbff878409131300c5ab41fa2e7e69200cbaf606448f781900c3533b253fe650300c9138a05c7d581d00bf197c17efd7a7700bff3c4662fbdc7700b5280107efccf90⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1033,94149,0xc1dc3491b1f621f000000000000000000000000000000000000bf563310de24bcc000000000000000000000000000000000000b9461d79931c37d00c9d70ba82ca01e800c56e8b6bc0ece5d00c9392d3b50fdf2300c3d60d9ec531c7000c76b5ca6db8d7a800c1e6f0613e99f1700c56035ebf6e523700bf7fbd6368cab9500c1cb7e6c85af97000bb1c577fd65f8d200b99edaa36cc73b100b114ea5fef7d412000000000000000000000000000000000000c301b58935af0bc000000000000000000000000000000000000bf7c567912f0ba1000000000000000000000000000000000000b9a937289a8c5fc00cd585f1daadfef300c5876b8a90e0c5900cbc9e9f2cadc4f200c3f7aac96221db000cb09a5745c72a6900c30737819d860ab00c9017e6bca37f4c00bfa6c393198314900c54fed25069c26900bb4f06c8d5d031300bd2f4a8789fe87500b189ac3d89de8b0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1121,94402,0xc998751202e9a1b00c1e149028813a5c00c90ec5bf925c95500c13600a49bb16ab00c7388d8d97e555400bf4415d9a8afec600c52a854f60d7bc100bbfd9fbef9977b900c1731630e10501700b76d25b8afb01dc00b940488464ea0ab00adac4cd239486fe⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨616,106773,0xbd123f4c590815500bd1b857c73fc6eb00bd219cc8ec6bfd000b93c08950b21c0400b96dae57baea36200b989f830da31c2a68b197143b40a769100b39c49611f4861b00b5107c0a52c6ccf00c5bdfdd680527f700c11e9b93bc7a0e400c5058eda73f0d3700bf43bb3e9eceec700c30a3af2bef44f400bd25c31fe79060e00bfc1128a79f3c6500b99beb9ba42d2ba00bbef00319efd51d00b53915fe04b0c9700b3d00502e6fcf9100ab33ac9e9e6bb82⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨280,105516,0xb946fceea78cc5d00b950de32698e2ad0000000000000000000b5939b64c4d21c600b5ce0feb0e4e7740000000000000000000af2d39f33f944db00b1145eadd9e0dd100c1fbca1109dbcdb00bd43215d1bf596400c12d82efb1a14c900bb72264bfb71c8f00bf38e40858771c800b957c121206183200bd11a7bb695f9d800b5f4f9a9ddd983400b948a925e43eee600b18614b8f042bea00b11f404f165205500a7649eee7e10ce0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨332,104584,0xb594d11d24b7854000000000000000000000000000000000000b30e3b2a2601ba5000000000000000000000000000000000000abe377eec557d9c00bf2a362fb73935500b97a63299915e7e00bd65c3439c333ca00b7b68d5d9002a9400bb7894304ae211900b59de4aba40810d00b94e657850aebe300b32d7b3eb492c8600b5943908f7d6bad00ad9c03b4eefe72e00ad4c2115accdf4900a3799211f1122ce⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨417,104372,0xbb68bde72facf9a00b5c67a01a35054b00b9b114654edbdfb00b50757b7193fe7b00b7c62c4ce91efa900b1ecfedba0563ec00b58b6d23dcb674800af552d539c2b48d00b1c09cc906caa9900a97ff25fe9b9ac900a95ebfc04e2611b009f61038509be088⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨295,105428,0xaf09fae877a5dad00af12b3e3c12be2800af186e72b71a92500ab29b841b33536e00ab59f6dcedad75400ab757411ec268db68a342f20ea054fdd00a568340446bad8600a5df0e7f893b9ee00b7b7c91d2c73f1000b31121b3e83a1a300b704794fb6ba51e00b1376f9504f56dd00b50b0fadb6d6d0900af1c559ac3c153800b1bf98250a8b88800ab86e5a1157989200add7ae8e7e2aa4d00a713e5e108dde5500a588495f8d9b676009be73ad60ebf9fa⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨262,106402,0xab3b88114e4d63600ab450285b46c7d20000000000000000000a775d6a4cfda6c800a7ade3b8623db4c0000000000000000000a105891330c6d3100a1e7bbb93d2f83d00b5050ff1fdea07000af40be0f483e74700b332e1df1945fcf00ad6b4d335ef1dd600b139f9cd28b9a2400ab4b9d0bd18bc8c00af0bef5e8a3470000a7d339c30650ae800ab3403ed2fd5f5500a358de00919cc6200a1ff1d3566934d20099300818b8554e9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨295,106549,0xa7825fb28df1638000000000000000000000000000000000000a3f104b8b471f390000000000000000000000000000000000009dacf735c7826b700b1364285f5dd2a900ab7a9139d988a7100af6cddbab8d666c00a9ada20d346ce6200ad773592152f71200a78b1c34e570fe400ab43b1f653e672000a51623aa269193b00a7797c6af24c3cd009f6ebd97b68afd4009f3482740a19f720095500ea878fdd93⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106710,0xad753a61374049400a7c3e46fbfcb86400abb5f3bd171076900a5ff805a32d470b00a9c007e73fa5c7500a3d24ef685f5cfe00a77bb97d603bf7100a139513f936731f00a3a321689952209009b58677a8a04b83009b478544a6211440091258c70eac387d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107473,0x9ff93e8e12adb0800a1048552f6a6ae200a109cabc7f29c5d009d1aa4d26187b44009d45606bbd0b6a9009d5d88cd614610d00952dc3b7504166900975d5069295f27b0097c0bb5f5e0fb4800a9bcbdf9ac9b15800a50c75a6617d2c600a90259fd8e99eb000a32c173aaa9daaa00a703e6d9635186900a10d485bff4c2e500a3ab864ad0ced99009d6cb762a324dac009fbd525db6ec2f40097ffc9872db8b440097506e5e14c0e35008da9abbbd2a2fb7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107823,0x9d2c18e544310cc009d34ce1be3a6923000000000000000000099662e75ce3ddcd009998db4eade5160000000000000000000091e9598fc1ec5eb0093e26f56856f5b800a701c9182e4053500a136c9ddb5189f100a52b2a3a2ced512009f5b91fbefb285a00a32ec710fcc4d0d009d3ac84c8c92f8100a100161012bbb560099ba12384b54537009d261ac39eccba000954a9e11240caf20093c3fabc981e661008b125e42efb86f9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107280,0x9964df606f4900500000000000000000000000000000000000095c87ccbab4f7410000000000000000000000000000000000008f4e7f352823f3f00a325c25ad747573009d62587c03728c000a156aebdefb3d47009b8ef389467f501009f5dfcc70c940e900996cd1558c807e2009d2c029eab3d52b0095fe9d765145f4700995b2b0c7eb2df800914790288c72d83008f729553d4d289d0081badd5d0c3953d⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107095,0x9f4847322f521a400998bcd7384d40d6009d7ed07f72f89530097bcf9bb86339e3009b8451eb9e3acb1009591005c85c919000994427c16def981009305226acee4dc2009553bed0c57181e008b9b5fe023eed250087488326558f372007b0647027f99a8b⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108309,0x91733b1a87335d6009185c57a38320f300919044e3c0b8c71008d501fe4608ec01008da918bdc38c4e4008dd4e6360ec70f700830779fb5fa76a00087391fdf4a879630087abcca02a51c8f009b6847d04d90f590095b04f4472d453800999ce7c94acca540093db40ca4927dba009793a74038b2d380091976c09aff835e0095390083b041e64008df092575b14a24009110a7c80e48e090087ef9826670dcca007dfb40db52988ed00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110227,0x8d743569ab8ad4e008d84ef654574e7d0000000000000000000895217edf98dc310089a9f2dee99898600000000000000000007d8cec5f37d6325008342e25b20105260097770076a1343e30091bea38111d65620095a5a6d0d937296008fe0c2289845885009393062ecee1e96008d9009c352dc6040091354bd7c93c6320089e0226cd59ed19008d22ecdcdbe483c0083ff6c9c9abcaac0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111473,0x89783bf5ebebc9c00000000000000000000000000000000000085740253cd05e2200000000000000000000000000000000000079994b80e2f5699009377fd27936da5d008dbdab98c5f66710091a22641b71f60f008bda58f3cabdb0c008f8b643d58e33890089857ff5baa6ae8008d2dd4276bf87f70085c58260b9775e000891fbd08d776d92007f82002abb66bed0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112412,0x8f705017cb71d7b0089b300270494bfe008d957d6d54115bf0087c97f2968ba453008b78c0dfff0825600856d9337b9524ca00891471690bfa33e00817ae2acec9e8300083d2cad94bc8d9c0075e94d7dacdef460000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4111725893205483515370591626193356899806718591026566209246445087

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
