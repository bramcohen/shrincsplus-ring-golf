import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,62,31⟩
def factors := Factors.ofNum 4275 5201 4442

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d346b0ea93fffca00d346b0ea93fffca00d346b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨53,65538,0xd5d113f8981ebbe00d5d1d25c0c8ad570000000000000000000d72cdf38f619bc800d72f7344fb1075a0000000000000000000d74e2dee18c9db300d761fdc395901e300d90ee88599bab9300d5074375f15929100d96998feb32b5fe00d55f893462c891200d9e21fb1cc4424500d5d25411e9c0f8a00db408a8dd497b3e00d731161c90ae49b00dba24019188af6b00d76e1dc4c1a9ae500dbbdceb14309d2200d1e462eb49ac5160000000000000000000d722cae1add65d000d72343c1c2589ea0000000000000000000d777f72b82c87ed00d77b3d4805d60740000000000000000000d7a01946c91c96800d7b9415dcddc16000d5774c458b7e30200d5496aa655e6bef00d5f4e3927dc104e00d5b7c411d2915ad00d74dc7370a27ba300d723961bc0f265a00d7bb3b3df4d872300d77d511de440bf600d91f41486d4c35800d7c8a6c14aeb4ba00d91e7e63912b6d400d306e56457aa6ec⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨67,65538,0xd7328a3d9fb7d26000000000000000000000000000000000000d7127666514cc1e000000000000000000000000000000000000d50ce66ddd2f9fa00db3064631ecb57900d717cfb6fec917400db4ae421a39d9c700d72e36018ed031c00db59d0f4d04d93800d7337e2a88f3fc200db4f54291e3746c00d716c079e827ee000db07fb3f7064d0000d537931c07254e000d7208a49f29527b00cf515ca7bc70024000000000000000000000000000000000000d77f48fbf4c80a3000000000000000000000000000000000000d756bee6ec1f9ac000000000000000000000000000000000000d54c56e5d1ad5eb00d7aac18c78e42b500d75e22e9fbd9b2400d7d0883301f426800d77a1482a39c81400d7e63c56b5c15e400d7807eb6f7affef00d7d89c68187645f00d75c31366bdd47800d773635e64ad48300d58286c9b7d4e4500d3823bbd026457600cf975d860b73a1e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨180,68956,0xd7c2b3a5f3a6e4c00d75f40759ecf23200d7a2f7e57cf3a0c00d740bb7bc86b61400d76b1a531e0f94f00d7074f75044058200d71951836a246e600d56ad5fd20a7d8c00d54d6238e18df9c00d3244a63adc76a100cfec6b154dec28d00cb52a1775e7dc22⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨340,76054,0xd3f7ba04b3f46a000d50085a6b9f8e5200d50394f1c9ec7ee00d1ffb96b37b636600d3198409954d23d00d3282202e79a71100cbbd090b196df4b00cf15f759c3c449900cf707263ab0ddda00db09ba6ffe3c98a00d5c15eafccf1afa00d9bb17d660df3a000d56f01838ea191a00d951e532cc8937700d505aa98cee117700d7c1b6d89351ab100d3316888a7c448800d5b62e6d6a909f900cfa7d25c9dae13100cf7515186eaec5d00c5f5069240f2bd100d3f4842ed4bf84700d3fdd57794bce4c00d501fa06da520c300d1fb833f58c0acb00d31768f3a5d25f000d32606ecf81fac400cbace80518311c700cf11ef18437513800cf6c6a222abea7800d77ab212a01e1e500d5bed363e7427ad00d73cf1f34a2946400d56ce55ec15cbfc00d5e4dc315e349c400d5040faddf46a4b00d5442c2c45fcc5b00d32f4d72b84983a00d33d1a80bf2e38a00cfa3ca1b1d5edce00cbf8fe31675d7f900c5db34feed940c3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨487,81104,0xd1ac17969995f1600d1b3b1980d36c940000000000000000000cf9329940398e3b00cfb8c9b3ea8c7660000000000000000000c965ebff159feb000cb71e591b05eae500d90c0defff9f13800d3ba9b26a69275e00d7a23b5590aa2c000d3512d77f0fe75f00d7279e4908bf76f00d1b8f35e41f3b6400d56a17b6449829300cfd19a964146d5f00d33e15cbcd5c79f00cd063107c377c9b00cb622eb7f33c1d900c33548f5f6cfa2b0000000000000000000d1a5df8cb35f80c00d1ad700d86f8af30000000000000000000cf8b25e42ba3baa00cfb09acc121386b0000000000000000000c948ac0b53e948300cb6207a40244f2100d57fb58b5430b3e00d3b5480897ef60900d52ca1013decaa000d34ce8a80ba642a00d3aa426f4ebefdb00d1b2ab5a66ec1a800d3064def341532200cfc950419727ef400cfceda3457c868d00cbfbc18af05d89600c7f26a11b5b52c000c3012a8a422087b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨479,84660,0xcf48192b5ea5d04000000000000000000000000000000000000cd270f9fa694874000000000000000000000000000000000000c734a6287f3a8f300d5cd3e7fa68729000d176aa9560e29eb00d557fb4162e8fa000d110007b4c741ec00d3cbe269ab85e2900cf4cfafd107bdb200d3063f5119d951a00cd3ed29d5b9c6ba00cf9bb820897962d00c916e817e6fa08f00c7b4403403e315700bf3e588f247a392000000000000000000000000000000000000cf3f73635353699000000000000000000000000000000000000cd1c3f0a325aab8000000000000000000000000000000000000c7111555e06afe000d34b1976b02afab00d16f0051a6e472c00d1f033996cb83e900d109f20d7c8d5f700d14ccef3fd87e1b00cf4446c74ed547c00cf7db40bc4e8e1700cd33be54121586c00cd2d7b7ba9c446e00c9030b6d261d06300c534eb01b3a828b00bf00456f165d35b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨438,87718,0xcffd706e37ecc2f00cf1285ecc2a156a00cf6fa512813840300cd7cb357ce530b400cdd495f2154dcfc00cbb1b558aaffcba00cbf3b4feaaf229400c96df9157efadc900c95bb447b7fda2000c3b6cbe02d2807e00c1614541c11788500b9a8a68f6a0b168⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨299,90804,0xc7ef4fb51883c6700c7fea89929226e000c9045e7d9fbd0cc00c53a3b899df974800c56dfbc19abba5c00c58b7869192d75d7abd602ecbe8e8c7900bf9e22cd8bacad200c112fbf7199e27d00cfd8a66f11c378e00cb753775538a63a00cf450bbd99c778600c9eeee207e000b500cd840c58b653ad100c907cd7d565a06f00cb7772f8bf68e9700c59e2e840f5f12d00c7b80534198d92600c13c8cafdd29cb700bf7c312753365ca00b73878b220cf64800c7f0893e08ec65b00c7ffe222198b0d500c904fb4217f15c600c53b59254b4185700c56f195d4803b6b00c58c9604c67586b7abd66b6d527ae9dd00bfa048cd5d7cd1f00c1140ef702863a300cf30c38d22acae400cb75fe95d9f22e800cda5c9b94794bff00c9eff9f9a10ec8d00cbfa2aa6d2ebbac00c9086a41ce8e56a00c9eed5c6d46d95500c59f4c1fbca723c00c728f624d986b5900c13d9fafc611ddd00bdfb9e67c45eb9800b73b935db1382b1⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨372,93166,0xc528818819291cb00c531290fffd4a650000000000000000000c18842bca21ab9600c1c3f97dc7a38920000000000000000000bb348a51794927000bd1e806d4a64cc000cd28c60a2c5429b00c7cfc8f7f152d3900cb8e07de5654ec900c72b9f7ff8b8a5f00c9cfe1928b1dc0800c5372f635be01af00c7bf3720bc3cab800c1ebc3722aa3d6900c51dddda09c524000bd922a074ba3f5300bd12c6ddc8504e800b3b10b65730e9870000000000000000000c52fdf95b8ccdc200c5388abdaeee34a0000000000000000000c195333d935a8d800c1d100e470eb31b0000000000000000000bb46c2acff8957300bd2c30eebf63fc700cf50ce00bb9ee3c00c7d9da124003e8700cdc3b85e0bea11200c73230b25dc26b100cd0739fbebb8cde00c53e938952fed6500c9fb8a085ea0ba900c1f8d96076e3e4f00c7446d2edae683800bda00e5fc441e9600bf37d740e2bd63a00b3aca67aeb8ab08⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨813,94078,0xc16a66fd3219114000000000000000000000000000000000000bf054b1c8ad1ff2000000000000000000000000000000000000b904c917c97eeb000c9659a670b7078900c5164ad9cc85fbe00c7dbde27627c2d400c3652a5779c092000c7145a45c1cec4700c17282f9b6bfe6100c50c4276ae8d36d00bf24b4fab1e864700c15f453456a6f6a00b9b70f80c16f37500b94e5cb2ec5b03c00afbf54bf415d8e0000000000000000000000000000000000000c17d1d753d0a13d000000000000000000000000000000000000bf175e61be79101000000000000000000000000000000000000b92ccdddb16f2fe00cb95d6e2c1b37c400c52252a6e81f93700cb0e073b513e7eb00c3754ec7e668a7800c939a112fa9b30700c185589955a24a000c73071cdc0c8b2f00bf3724ba6928d8500c38ea7020df72c100b9e5f69f2ac912800bb7b76a3eeccaaa00b123992645c56e4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨906,94332,0xc7e3cb4d5ec9d1100c16285caa8e12c600c74100692ed0e7e00bfc7d92b4894ffd00c573246717635df00bddac0f7ba3182700c363960efa8dcb400bb72683afa1b64900bfbdff4838ff13d00b70262124d47d0400b7936a4bc337dd200ad35bf12895e693⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨530,99719,0xbb3051fe4bf7b2400bb39dec4fcef5d700bb40246db3d6b3400b77a5f80d170b4100b7b36dcd2c7d75800b7d3f0455c5f0677ab108aeb0510813900b30aa3aaa87b47a00b35e1e79da23a6000c39131d211aae8d00bf11ee333cdad4e00c1f77503c7f90b900bd4b6fd454738b200c1132510fe6b19a00bb446a5a704d49500bdf1d2d28337ea700b7e89169616afe900bb26c93f6ff320600b3913596d3c090b00b33357e1e14dac100a9c647b1330312d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨319,100628,0xb77c4227b75353600b786f0615458f910000000000000000000b3f53a247c168b800b51ccf9e08df2c40000000000000000000ad97e5b679a1d7900af7291e6fd08b7b00bff5d4809dab06600bb5101f99e093e900bf38a4341c9138c00b99593c14aa92bb00bd55c1ca1686a8900b78e60220a1cb8100bb3b57e412cffb700b5338e969fc6a5e00b7928e90c3d1a0d00b10182d2cd3ee3e00af90619d572527100a7158f6f4d09bbd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨373,100715,0xb3e92449e0860db000000000000000000000000000000000000b15a466a7b07f4d000000000000000000000000000000000000ab56ab6c0beb9bc00bd3a40f50564a0200b7a2afde8e9354b00bb87e04166f373100b5f9035af63f8b200b9ae7136fa5333500b3f3601dee8468300b7903ea300e4eeb00b17f939c8b8c70a00b500066cd60b87200ad1c8e2a2b04bb500abe6c628c4f7be100a333c88583b5dd1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨455,100992,0xb98f44a63763c9a00b5074c590c6121800b7effe9ddf40d2600b33c259d9ef7ea800b70e4a3abc7eaa100b134eb12a4f1e7c00b3ebe920bb9948200adc3e781f566a3100b1283b445c67e0d00a918733315327cd00a912079b6e20264009f2fc9206677670⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨313,102219,0xad5b5c42a08d35d00ad664ab2ce0634300ad6d78a1f360c3700a99d919db51ed6100a9dd788c6e975ca00ab00f0d2939d1367aa30464499b1854b00a5112280208557b00a567f3368102e2200b5fbe664ace4d0900b149a56ba81874300b536bfd9edb499600af84e22baf25d1600b34ad1c11b8f23600ad725cce0b0d9c700b121fde0c9de90d00ab0c7e3d4865a0f00ad46894ae91e40100a59d14ebff8edf400a53f6866bcb0c88009bbaaeb5ea84334⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨287,103233,0xa9ac2d2f6ebe54200a9b8612003bd8750000000000000000000a70e464d8ddc31200a7342a9746c32c300000000000000000009fad966bd6c17f500a17f69f4d4c5f2e00b339c89afb0f82400ad929a690b6ed7c00b17cd0f8c2ca31c00abd78ea91eb857b00af945e1bf77c8c500a9c0e04f8e768cd00ad68ad6d7c84a7600a74d61cfc8f632a00a9b8e1010dd2fdd00a30a6d4caa444d400a1af9734507f74700991cdcbcbf43e45⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨350,103408,0xa7103160fc9d005000000000000000000000000000000000000a373bb1dfc34b3f0000000000000000000000000000000000009d6b404c5138b5e00af8440210bea51200a9ee5c6d339ea0b00add73cc3c25dbdf00a921face039292500abf6b92e39945c200a715fd54df1387600a9c4e627b94085e00a39caf5d22c011a00a718029a19c20f5009f28fef4c1720ff009f07f753132ee42009541e67abdf77c0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨424,103624,0xabe74612322f89d00a7335ae2778b43900ab26e55f56621d800a5676d654cd067000a938d4988b7670e00a355865e38adaef00a714f649732be80009fe5ba10f6b7ca800a3454e5718617a5009b2af0e36c05774009b2d7b26f3c6b11009145c177e546fce⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,104694,0x9f7fd2479333e2b009f8be8187ce5dc0009f93d8068aed69e009bc124cb093218e009d02ea0cc071959009d167b69f5015777a951cb9b1dadc712009726509dda2f86b009782daad08d3cac00a933289f6eccaa900a37df166a55f26800a76f0597189669600a1b7f23802f072100a57d940b89f4dc3009f99405da472db100a347324f93efbe4009d22e62d3d24d2e009f6aef1bc3d06880097bb7d307acc79e009767aa16d6406de008de12f22a12ee30⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨265,105496,0x9bdb69f657ee669009be8e66f14b3ded000000000000000000099280fbdd1c0e2d009950f977b2ad2c6000000000000000000091dad0f64bc11b10093a144812e6809b00a57a1e4ff84a107009fd1792ca84d0ba00a3c13ca21bfeb0e009f0aea0fe00a90900a1d3634ac11c7db009bf24a649a00b04009f994edb36f03db00996c31eb91078d1009bed93c17589f64009520944a6b13a030093e9f5b9d37b704008b38cf69905eee3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨327,105480,0x99303ad9b02c01e000000000000000000000000000000000000959a4a000b4f1710000000000000000000000000000000000008f93a07b9d5a07900a1d45f9a54be7bb009d1e7750288927900a116c9f31d37c12009b49b82bf219b0e009f2405f9ad14953009936a7510d001fc009d02c88561fe4460095c6b95f627ac8d00993c03b02f472d9009145a7e556851dc00912e16a347d735b008765843890d8b57⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105570,0x9f270faf31ad670009965f80f6a027d6009d5eb76a87e12cb00979b3a1ff916eb8009b6dc7434306c4b009580930430c932800993efda4457bd3200930e32686af2e6b009572cd7731b4f7e008d4da9aba0ab2e6008d5c300ced28fe8008352c7215f4a673⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106242,0x91b830e2c34001d0091c5382233b6fef0091cde9e90a7be96008f049b6d3317456008f2975751d22ef3008f3e4ab5c9948cb008741a340c7079b00089610fd9b5ca05b0089c1610927cde47009b70ad81b9313370095be23fbe8f02580099b259ef99d127d0093fad739ff9c2830097be62d0debb9a00091d3abe3adac4cf00957b6ad08ca0d13008f4b62666c0aaa10091a5afc2b2626c30089fe77be034575000897f09836de66c3007ff815fce9f4e08⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106485,0x8f139a32cd04f0f008f1b0bf51c4cc0a00000000000000000008b5cabc7c9da67c008b89a87233e495000000000000000000008510fc3854c36d70085fb82b8573d2700097c15015760df4c00930f990ef854463009708a77203a0f3c00913508ac521884f009511ed51b037136008f20267e02b2e3d0091dec657515cc98008ba71c091571702008f22a23dc4ec556008755b1602944be800870a95382df69c2007d4fd72737f17f9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105897,0x8b56c97998b347d00000000000000000000000000000000000087cd0e8890aa0b30000000000000000000000000000000000008181112fbf0281300950c7b4cb6b934f008f44cda1cdc40a800933dfa8a824ef3b008d7410873e1553b00914bec95c765781008b5ddc8609a4047008f253c592894ff20087fe946d1e57120008b63b88349608fe0083618833b278d650081cdea6c1a9e22b00754bf95edd9cb9f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105784,0x9138b025147c157008b7a0196b3c62c3008f71d9bfb5d51fc0089afdc68fa5acca008d7ec21ddd8289000878f3f1410f8c66008b4879123f5214600850f0084362075a00876803601847ffc007de0247ebd7a8950079ea223127964e7006dbf5f611fbe0dd⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107105,0x837fbc5933c425200839231f30b4121c00839ca59997f3237007f6c48ba9a26b69007fc89e412a57cb8007ff613739cfba7800753890d7cf43cf800796ebaca20e9b710079f493025c93404008d64658b4f0e72f0087ac97880878759008b9dbb6c1ae74c10085de236067c311f00899c0be0f7d30290083a3c4bbe7a72bd008748467294fe69c00810965a2d3f701500832def140b4ae5c007b21d9e5e8b28e00071b1fc13932e20b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109123,0x7f8cb6d87f9fc8e007f9dbc7f722233900000000000000000007b7abfd08cc6537007bd737890fe2b7c00000000000000000006fd6e028335c5ca00757a28ffe550ccb00897fba250a8fbda0083c9d943a9010f20087b483af0157f160081f37c7066c6f8e0085a87334d10f488007fa90ac1182017a00834df4d2481b71a007d082227a9acfb9007f48682b7232b6f00772b36675f66f650000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110443,0x7b9bb628d698a2d00000000000000000000000000000000000077a83d5f354b60d0000000000000000000000000000000000006be58d5e695aa3200858cd40fef19e61007fd711d7543e3730083be15c3a152e15007dfba27f0e272aa0081ac7d2c9fbf3dd007ba987cb4554142007f4e44e02c6a8ee0077ff3a8eed44286007b48ffd59cf4f610071c414efc0141de0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111493,0x818fcad94f72c1d007bd8ac603735196007fbc4693152e9f00079f67b2574aab3d007da25227e3161980077989fc3aa6ba20007b384b8f6ddac8d0073b3a72ff81bfc500770cf5f4085872f0069223bb764627a70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 50794814143940601769498297369183836293367071760303223183699309

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
