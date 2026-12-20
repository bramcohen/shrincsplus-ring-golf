import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N73

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,73,27⟩
def factors := Factors.ofNum 4251 5054 4398

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33d7521f786b4c00d33d7521f786b4c00d33d7521f786b4c00d53d7521f786b4c00d53d7521f786b4c00d53d7521f786b4c00d73d7521f786b4c00d73d7521f786b4c00d73d7521f786b4c00cf8cd26a756861f00cf3d7521f786b4c00d18cd26a756861f00d13d7521f786b4c00d38cd26a756861f00d33d7521f786b4c00d58cd26a756861f00d53d7521f786b4c00d78cd26a756861f00d73d7521f786b4c00d98cd26a756861f00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨41,65538,0xd5d7bd98c36397700d5d87bfc37cfb100000000000000000000d73194931b41c6600d734289f20387f80000000000000000000d7558aa5c7162c700d7695a7b43dc6f800d912ad60ec49a0d00d50aea2286f114200d96ea648700567c00d5646f505365ff900d9e8fd701ec5ec900d5d8fdb21505d4300db4562a5a867d2600d735cb76b5d653a00dba9cb42bc915cb00d7757a7c6ff5ffa00dbcc45fef6108af00d32b12d9bf5f9760000000000000000000d71ddf5862cbe2b00d71e54cdde6f53c0000000000000000000d77211190b1317d00d7753f855fb30580000000000000000000d79bfabc5b3385c00d7b46ccde688a7c00d571c3cba43791000d543b2af03b9a1600d5ed883cc6b681c00d5b029e64f5de5900d748f72a38141e300d71ea4d40198ea100d7b53976f03735600d7774453216f23900d91c3691a37f62c00d7c362cb58d2b2800d92021e2c11aae500d33df4510583d5a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨51,65538,0xd73ea39a653dc0f000000000000000000000000000000000000d72091ac8248c4a000000000000000000000000000000000000d52cb61172ffd9a00db3a13d76372a7b00d720d11ed5f672800db561a67e269c7100d738a614afe519700db66e36a58f60b600d73f9ae334fd45000db5ecb83572aa2600d724eb14982fd9400db1aadd3ec61b8b00d55814643d656af00d77282336e8f04800cfd896497efa028000000000000000000000000000000000000d78224876acaf91000000000000000000000000000000000000d75d3c2fefa9079000000000000000000000000000000000000d56812ffc395af000d7abdac7401b81f00d75e476bfbb1f8f00d7d2a25c5913b4800d77b19ffdb8e24a00d7ea3eb2121280700d78355a6622168100d7e03dceb1c8d8800d7629a013daf88300d7822d44ccc871300d59d96022b11c1d00d3e277631adfb1900d114b7eef3dc81d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨153,68627,0xd7cf00d7d5e657900d769101209398aa00d7b13e24b9d678400d74c3a6ff15b87900d77b9b4ce07ea6200d71496a82ab258200d72c037de0cbed700d58835c1211665f00d5740e6b008309200d3584fe6a56f3fc00d15756093157b1b00cd09e6a421f4dbb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨354,75340,0xd51832e9945a44600d51d17b257abd2100d5204e7d4fe137500d32aaef2c18accd00d34669f27442f7600d35636dc198801100cd3b4e78bfe5cea00cf6207f176bc75d00cfcc9d830d2ad1a00db1bc7488cdc09900d5e18c044092ae200d9dec012f0e412b00d58e830a581222500d9739226e858a8500d5227f0d818e2aa00d7fc8d79f7d7cf200d3603d9dc63af9d00d7054d554c0f1ce00d106ec40e713fcb00d11d28dbd63602800c77c954485569b700d5160551a84cbba00d51aea1a6b9e49400d51e20e563d3ae900d327be06b829a8a00d34379066ae1d3200d35345f01026dcf00cd2f586c55d7c6500cf5c0ceb41b571b00cfc6a27cd823cd800d788bb633e60b2c00d5de2fc0350dac200d74c774be611db300d58bb23117b0d6200d702bbe71ee60ca00d52051759580a2000d5638eda720747000d35d4cb1bcd9d5a00d36e39ca4003af500d103eebdcc907aa00cd74db1ee887d4000c76558c5c578c0a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨528,80145,0xd1f726d65d27cf900d1ff7f8855c2c5c0000000000000000000cfeff291633069100d10d321a38d44510000000000000000000cb0376184095aca00cbec9217822856700d92cc4735239e7600d3f2e1cba13a3a000d7dbe9e8eb032e400d38207f930d094b00d7570ec54cba95a00d302a21d60fbd8e00d5afed0361bafad00d11b2ba88864d0600d38c8e534eb33dd00cd53c85918e346a00cd0b3fa9eb3f07b00c3e648f106100040000000000000000000d1ee353f9d371ce00d1f6810ca480e040000000000000000000cfe3fc0af7a18f000d10718a8a9211a60000000000000000000c9d7f7b28ac018600cbd34043aa73f6a00d5a2045e61b323900d3eb8225bfc8e8100d54c0ef6cdf9a5500d37c086e74b1bca00d3e00bec075b29e00d1fc3cf627b86ad00d32f863766556fc00d114ff101b2376200d1179e59e23587500cd468f20ddb153400c96c51eb0d7c72c00c38839961b062a5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨490,83671,0xcf9480051fad1c3000000000000000000000000000000000000cd7aa8e53df1707000000000000000000000000000000000000c7cb3c7e0d6b53f00d7101d26a759ddc00d1bc2843e2cb97600d59b7e9f931b6f100d1476103b7f5c4b00d5183fb7789636100cf9a1f14bbcbed300d347d32812600b100cd9682e1dd25d4400d10c5d14bdf314600c9819458042b94a00c955f5b525d1dc000c107a7aa000c214000000000000000000000000000000000000cf8755db41a711c000000000000000000000000000000000000cd69967fd2a23cf000000000000000000000000000000000000c78f6719ef780f600d37b4dad7fb9b5c00d1b0f580c66d09400d32019385a176f700d13e6250449192e00d189abefeac289d00cf8ce051fe0c8bb00cfcef29ef184f4100cd850cead23eb4a00cd7cfa32209c4ed00c960691e52ad26a00c5d553c8328aa1f00bf9ae0fdd300181⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨402,86779,0xd131e528751148200cf525eab2be7eb700cfbf45416a22eba00cddbb305f38cb4500cf224c340699f8c00cd14e09b75e82ef00cd3ddff7bd048f900c9e4aa6f01b01d200c9d0dc2bc11791e00c5480746cc007e800c31d027dad4001200bb7710ed2217707⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨271,89833,0xc94c4d30b81ee3b00c956196026253e400c95c88ae0fd3fda00c5bda02f387b68900c701148a4b60f8f00c7149af61dea56790bf259890b6bf34500c142a13808ddd3e00c1a82c5c41faa7900d12ec3fb6f6082d00cbe041ada5de11000cfa5c114b940d5800cb4311552e8589b00cf00883d43d524900c960eafa3377fa500cbff453b0d34a9c00c720fec7bdd362f00c93fa4e8e2d533a00c1e6519a737dd3900c14a5f2f855040d00b924673a5e4f62b00c94d20a1f6dcc4000c956ecd164e31ea00c95d5c1f4e91de000c5bf2df94307cec00c701db6f50a72c100c71561db233089890bf2a7f614f0394700c14445e0256731700c1a9d1045e8405000cf7ff982f36c31800cbe1468cf5e96ff00cf0d092638be84600cb43c2cac9c3bf500cd48e437feb30a600c961be6b7235dab00cb4ae39408f472900c721c5acc31996100c7a634dc816dca500c1e7f642900731100bfb0bf0bd8b353e00b92722ad11699d6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨386,92066,0xc5a27cfc97d401000c5ade90cce098a20000000000000000000c32612e9e832dc500c34ecbba3141aa80000000000000000000bd02afc5f6663bf00bdd33da13cf127500cd8d931086d544a00c9383273ec150fe00cd0e6f7bf730d9500c79a032715691ff00cb41f6f1be6dc8c00c5b5db3345213a000c940828d7b618a600c369e4701f52cb700c5b2262d748abed00bf415073a83d01f00bde42b891f8acc600b59d2a6f16988bc0000000000000000000c5adf9e0822e78400c5b96ad4747f42b0000000000000000000c33071b94d9d02500c3593a7ba1693d60000000000000000000bd17f8b4724893d00bdea6cba87131a900cfbc11734599d5500c93fd34ccac1d9100cf2e0fa586691fa00c7a4135c7b83f8100cd679dc2a3a2bf600c5c1604fb80361c00cb65fdd1e6ff42500c3745d4fe0bea1400c7e4eb84655bb8500bf4d0fa663a26f000c10e65303c558bd00b5916932fde81f4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨787,92844,0xc30cf0006dcf310000000000000000000000000000000000000bf99ca012abea73000000000000000000000000000000000000b9cabeb2729ccc100c9f6bccbcd36e8300c58967dc915645d00c953c3d6121490c00c500f9f50877be100c793afa53fca62800c31280b78931e3800c594aec7f423d5800bfc5fc5fe55183000c31743ba2e1241500bb73688028a965300bb3de7c28924c1800b1c20be21ce8b6e000000000000000000000000000000000000c31c699704bf902000000000000000000000000000000000000bfb8cf986653a44000000000000000000000000000000000000bb0cf3d2d9e64d300cd18c3bff14341f00c59c8d761e157e100cb7b7f8cead1d8900c50e02ce6de185600c9c2e4ffa2f01d400c3221271692010100c7c401f87640c6600bfe59478ec88bee00c537ec35c3d583e00bb9e10d3d7d6bed00bd63150cd90e7dd00b3267ff6866f7c3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨864,93034,0xc960123814aa78700c309d78b6665d6500c7dad3de78f4fee00c15c477ab19920d00c718eea0922c9c600bf760b1ba1e495100c51620e4e9afc7d00bd330a61419362b00c170711a65820e500b7df6bffae2bf4100b98eee32f28e13900af55b0a162b58e7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨536,97893,0xbbf726fb947363500bd02f964d22879b00bd07d5413a9b32a00b94e2c73aebc5cf00b97cf072412102300b99795ece6c661200b30776df5fba2bc00b503b3518ed5fa900b550b6739b5ab7f00c533dc6d02b0d4100bfa8bd3bfba882f00c38a9fa39aef57900bf071bd6cbbbdb800c1bc3a1741f92ad00bd0b24b05ee243200bfa2d63af4936fe00b9a87e9767469bc00bd0a861e5aff52600b57fd846edf77d900b541edcae197c9100ad044b744fad5f9⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨335,98802,0xb94d97cc821dfaf00b9563ba09e55e500000000000000000000b5d519cfa4640cc00b7078b3ee99c7450000000000000000000afb2c4e0a9c064500b17a388270c144000c1995993133cead00bd15ac563d8919900c1046c5aef5787500bb560ffa445ab4300bf24ff1947c6b6c00b95c3e3fd05684800bd19132949ff69500b71acc933263c8200b97d5ea9f0ff4ff00b30108aaf51c72200b1c1d4bceb686d500a94cd0e3cd69c2f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨389,98946,0xb5c58acafc93ccb000000000000000000000000000000000000b353ba5562670da000000000000000000000000000000000000ad7dc5473aad38700bf107ae3d43837100b96e74cdde2f35f00bd5aafdf7feb1f900b7c3f8d237d033c00bb874b37642301e00b5ce3ae3b12bf5100b9790e9ff67dc6000b37479dfdc7ddf700b5fd58ebe55433300af2e1bd063051ba00af237c2cccd5ed900a58982f4b6ef290⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨458,99326,0xbb6f61e07ae976100b5e8b536c7fba1f00b9d1176d2658fd500b52b9c0d148ee3900b9040dcba03586e00b32e5df12982a5e00b5ea20081bc5a9c00afd178d3680ea7e00b338bb99786f6cd00ab444f06464303e00ab5e6508479488800a1a840a7b202ddd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨332,100579,0xaf69c4ab158a3ad00af7477c26aecf1000af7b7eb756909f500abcab5e33ffb24100ad0643fc07b018e00ad1904752c8908f90a54b5e34412b88a00a74e5adc79c351c00a7b2bf39f33358700b7ef0c5f7b1b69c00b343fee5b11116900b7349b5d4b412ef00b186523c61a9a7e00b5515259913446200af804855551beca00b33314ecaa3d61100ad24eaaa76fb1cd00af729efcabead2700a7f030105029fcd00a7a870b3a3c43b1009f439c643532cbd⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨304,101568,0xabd8e0cbca9d5e600abe55363c7858420000000000000000000a93e5c5c3e008df00a966b3b366e75a10000000000000000000a31d0d84380c75200a3ee99081da685200b54446c5a2c510300afa361a37a278c100b3910e99b79734500adf5bf84e18d9cc00b1b55f54ff7de1500abedfc446bc556400af94e0e518e7fa800a98181d395b8e9300ad0709cc1feaaf900a54f72c6bcea71100a52f0044fe8fe89009bb316949ad9272⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨361,101735,0xa93e15c7e118704000000000000000000000000000000000000a5cc54d91fbcb810000000000000000000000000000000000009ffd69c51b1c48500b1a9d775ce5523400ad11295152f57f000b1075853ce7a1e900ab4748ae3df72c400af20668829bfdb100a9444852f963a5400ad0d35628d8d5bc00a5f97d8a21bd65600a960217313e5e8000a18fc954464066b00a1935128dfda4c90099064cdcca25249⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,101984,0xaf1b840e6e350b100a96836353fc153900ad5d8ae4002653200a7ae017ccad3a3f00ab7c76f2c16765500a5a62dd0bdac40500a95d230d79958fb00a33c979ef8fcd2100a5b37fd58a16d6b009db4ad08f8f660e009deaeb8db70d74000950a7b585f3966b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102706,0xa1fdc7cb675d09000a3060a95f8963f100a30ad04b9aae17c009f43cea191efba5009f6efc930982378009f876598cea020b0097d03ddf88951550099e3b74789377a5009b30e27de6e336500ab74fb84b300ca800a5d88b9d1d240d700a9c78905fba5ab400a516d02e2b7e44e00a7e87e64500f10e00a30df959812cfbd00a5b53ac6a50cc7e009f96bccdc234c4e00a305f414f120b16009b58dbf294df2eb009b1e8addf58fc4c009197942a03280dc⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,102976,0x9f4f0b195ccba4d009f5783316a84d2100000000000000000009bc6c7ea5cbda06009bfce6568f7cca80000000000000000000959b6a439e1b3bf00976a43a9f9479c600a7ddf5fed00845f00a32e714e3f3e68000a723bcac2eefe5100a16549df91e0be400a53add1eea4c44d009f5d4fcdc0be22100a32141ed5472626009d102577fee69c0009f77ec2cdfd23a50097df4fcba4cda4e00979ce0c84a38302008f19468ab57b737⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102441,0x9bb200e202c28980000000000000000000000000000000000009937361872aae69000000000000000000000000000000000000932b2b90915ede600a52aaa171f4ac3e009f7a2cd4162e9b900a36e5585e233e5d009dc16ddb4c6189900a18e41b174e27c2009bba5ebfd5d349d009f70fe001395b62009955d88b239bb6a009bdc97a13dadcf50095032f576d949f30093796884438303a00874eabf4cdc416b⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102417,0xa168fa7e1140afb009bc899ce5a45f73009fb9c17d9a0b859009b0e4b667f704e5009ddb6dec130a78d00990518f2a6d019e009bab45ba294b8c3009577b1596885e910097f2b0f67b11c7c008f7ac88d0f0c023008bd80b4bcb7ff47007ffabc00a4672ba⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,103783,0x9503dead238f14d00950ff11ac7deeb7009516c6ea463ffc50091078f7ab61bf450091478ff26476e8e0091671253d05010a0085f7655b23d1e29008b2297511e50b13008b8c2e48b0d41c3009da9b065760819c00990bbb24bd62dc0009bfec70c8282e810097353b4701993d9009b0848ec897d0c400951b6f3355b886e0097b923b4208271e00917afa472d04b2e0093b44702f879038008bca9ad17f1560d0083d83310efd839d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,105813,0x9114a8675f02c5f00912005c6c3fdbea00000000000000000008d1a8f86749133b008d5b9458ca755b00000000000000000000817b2ddcc968b7700872ba6007b868430099d8db06469eb84009526ff4c1b41530009915c872f01f59a00934cf12bbea08300097186b542755f520091279324707390d0093cd78d6b5cf8ec008d83b539305c8c0008fe2e3a34c486850087d9a0031681e810000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107156,0x8d265419b3233a3000000000000000000000000000000000000894189c6608b9f20000000000000000000000000000000000007d86ff68da6668e0095f76e554ce3c4700913867a764376a900952408596a75230008f5bfa284c93e2b009322d36222025f9008d2fc3ae5439006008fd8eda9a25957200897f900e16d22df008be9441ab71a2a6008366390bd2e37120000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108293,0x93045866691c2cf008d41ab5c305778600912a29101f4fd0f008b60d83cb31cd60008f225617c0c4581008929d6c439c6e37008bc1d0ca2a5740300854c96ac26a163e008792c7bad604bda0079d36dc3a3e6d6a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 26987957847330377381181225681094868547863360701716663275040398009

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N73
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
