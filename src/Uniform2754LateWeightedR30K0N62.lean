import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,62,30⟩
def factors := Factors.ofNum 4275 5201 4442

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d346b0ea93fffca00d346b0ea93fffca0000000000000000000d546b0ea93fffca00d546b0ea93fffca0000000000000000000d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨53,65538,0xd5d1d25c0e3dfc5000000000000000000000000000000000000d72f7344fc377a3000000000000000000000000000000000000d761fdc3972008000d90ee8859aa68bd00d5074375f245d9a00d96998feb46ae6f00d55f8934640966200d9e21fb1cdf5ae200d5d25411eb741f800db408a8dd5bdcc600d731161c91d54e500dba240191a19da400d76e1dc4c33998300dbbdceb14526afe00d1e462eb5a9bfd7000000000000000000000000000000000000d72343c1c36ce46000000000000000000000000000000000000d77b3d48074ca29000000000000000000000000000000000000d7b9415dcfd7e2e00d5774c458cc4f1d00d5496aa6571349e00d5f4e3927f7ba8200d5b7c411d428bd700d74dc7370b53ff800d723961bc206ab600d7bb3b3df66fd4d00d77d511de5b75ac00d91f41486e607b400d7c8a6c14ce718800d91e7e6392a208a00d306e564626b190⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨150,65538,0xd79fee5ebb6c63800d7574a53341eab200d7c48f128f0ec7500d7729294af99a6d00d7d96ebfa617c2500d77899a7564246700d7cbcb3b8e93a7c00d7548d4b8047dc400d768514d1f96a9b00d5767398bb9c58500d36b314b45fec9b00cf7b7fb0f7a2bb0⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69008,0xd5ee3c590c1879700d5f4e6206b1555c00d5f9466ef06a95c00d52bcb372a3b0ef00d543df3434e14e800d551975c46a9f2900cf6976b06b7db0800d18a4caf33e9cbc00d1fe36b389315f700db86cf7497efd3600d75607d2e1d6b5e00db693fa164e7e8400d7375f37aef1c2000db369071e5dde2800d5fc41b0d9bd7f100d9da041a301fda000d55a4c0c8dfa4be00d9129eb4c08668f00d32293b92b5e39200d36d9a75589ab6100c97c37a0fc9368f00d5eb268f7d6e05c00d5f1d056dc6ae2000d5f630a561c022100d5297500ec15d8d00d54188fdf6bc18700d54f41260884bc900cf5e9bfefcf67f600d184df567ca633400d1f8c95ad1edc6f00d914a36bab5a2c800d7541742f44822800d90078f0f4b8a3f00d73594044a02e2900d7ba32279cefdcb00d5f92be74b130b600d752c2d47e665f400d557f5d64fd515c00d588f29d88bbe8a00d31fdd0ccfbc6cd00cfe37245fe8296700c96511cdade15cd⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨616,76210,0xd3e9b1b4bcc8a2f00d3f0ae01c1220b10000000000000000000d302362beeacdbb00d31642861eaa3c10000000000000000000cd06365526dafc600cf034ad994551ed00d9fee268fd054dc00d5afb18441e250800d9a95293e8c663100d5601922818a5d000d94421500c7010900d3f57ea5dc58cf800d7afd104c72e36a00d3236c48063eaba00d5a28c12a1ddee400cf69d9365973ad000cdfde84a03081a300c5c416ca3b57e2c0000000000000000000d3e2aff8d28be4e00d3e9a324138f3460000000000000000000d1fa8c395539a6e00d3113a7c1c437000000000000000000000cbe4060d1cf616a00cdf0b67352738c400d76c1500749e2bc00d5aa7ec7e2037a300d73043d13650f4500d55ba60b60d450e00d5d11879c64a1f700d3ee6d8f7afc3d100d537286320682a900d31e550696a851b00d32e7404505c05b00cf5e66a2aee877200cb6381a6e8e8e6e00c56d86962fa19fe⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨489,81417,0xd1975c7038723d5000000000000000000000000000000000000cf86f9393ca7214000000000000000000000000000000000000c9b6e89bf63acf200d7ffe42068b303f00d3a61ee4eb7c56c00d78d82a9d0958d800d33fc0881f2cf6c00d7165824818486800d19c9b296e3033700d54db917bcd4abd00cfa280d30b4b11400d314ce97a7dd55b00cb84cc6eb002a9c00cb3430c64eb2e9d00c1c2acab18e3cc1000000000000000000000000000000000000d18c9f1f6aa1379000000000000000000000000000000000000cf78ba7420fb236000000000000000000000000000000000000c9845d4873c1be700d56e742a387ef8c00d39d719b1fa627f00d51dd933ffb241d00d3389a57cbee0fe00d391a95b91d97c100d191cde7033c36700d1e438b31134e2100cf93f088117c92000cf93c3ccda47b1e00cb68adee85186c200c7b206dc926a54300c16929021cd2412⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨433,85643,0xd334a4d5cfd22fa00d1503e0e99f630500d1c88f15e051ae100cfde9006eaa6a8600d12b5dd6a72457c00cf199d5542aae1900cf493402bdac22800cbed8a7f9c4d9f100cbd9b34075e090c00c734976b8fd736300c3eab8ebc19fba100bd2d47e86f29bd1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨298,89467,0xcb4b2e3aeaa0e5e00cb5525543956e5100cb5bb0d158d7ccc00c7ae35417bd09e500c7f3ff6f944332700c90de1abb69c4db7abfe8e5be452229a00c321cf29a4cbb5200c38155fe1a4084f00d32e2c8b95dbd9200cde0164c360f10900d1a60f32b3202ce00cd4394e31df8c3a00d100882ad6d48fb00cb602651292206000cdfa592822f2e5700c91a7f92825dd7200cb2fd866a6927df00c3bbcc8d5185d3d00c30992da84e945b00b9b75f557a24a8c00cb4bff2b584b3e400cb55f644a7013d800cb5c81c1c68225100c7afba4c5bfff8c00c7f5847a74728d000c90ea43126b3faf7abff218407ee0b9600c32352108f9c73400c382d8e5051143100d185462d5f7b93d00cde11687d8d9b8800d1118471a161bdc00cd444413b6d595e00cf4e374f47461ef00cb60f74196cc5e800cd4d39732f903ef00c91b4217f27584500c9994d0553da07300c3bd4f743c5691f00c161f37b08b95d000b9bbc7f8582e751⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨409,92295,0xc792da88bb4fc3600c79e5055224c7280000000000000000000c50f0dada8112d700c53793704e5ff570000000000000000000bd9e9d8d3f9077f00bf900bdba7e0d7c00cf87b8295ecea3600cb33449e6eeecfa00cf09440713b932000c9912ee7169545b00cd38c4c8a46308200c7a649d57f1496200cb316ee54e810fe00c55291a3dd0a75800c78c96a47fe989300c1193aaf849c48800bf73060af52739600b725630fb4ea5ae0000000000000000000c79493d6765121200c7a00e77c7c9a430000000000000000000c5103b119c13f0500c538d06c8b3599f0000000000000000000bd9bf11e197797e00bf9113a0564339400cdf9bdb388f0b5800cb348e7f5e39acf00cd589aa6f9e41a900c992dad56cabc8c00cb98229a4b6e47300c7a80b42d86c59e00c991b7f94e4805500c553d885762e2d500c7082cc0db9f36c00c119e309797b70d00bdf212b0b87eb2500b715a68454dbe17⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨463,93503,0xc3f1727801949c5000000000000000000000000000000000000c16a92a9b2b5413000000000000000000000000000000000000bb62b3dc16bd8d600cbe1aaea33eaa9600c777cdd36b1ef9100cb428f410dbf59100c5e5aa6e55bb9fb00c9798c15af44aea00c3fc58b55c7f07b00c7718f5a56b9e9b00c195749226f52ed00c3e8176b0bf78a600bd319f48be5f23700bbcaa271036a89f00b3504340af2a7a8000000000000000000000000000000000000c3fe069024715b0000000000000000000000000000000000000c1756c547bda1f7000000000000000000000000000000000000bb757664ea4fcd600cf1151c00d9db4600c7809e7980377cb00cd6e11a3cc2210a00c5f10d39218838500cbac7942fc10ea600c5047ad65ea834200c9a368b87e3cad600c1a068c45f0931a00c714f6e9da3663100bd3c3627cd5940c00bf043fd528f440700b348ace8ce2087b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨971,93949,0xcb4a31d1532f36800c3d938275203c4600c9b805ce6e1145a00c330a1e5a45470000c7ff41ffd4e331100c13d22691a2482c00c5ec4997fcf6a1400bdeb34f5683f37000c335f9c1b05030000b946467194b1fc900bb2320a5dea3e5e00af889f8a179e2a0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨592,99680,0xbd9205d6d9a7af300bd9ec80c7b7600400bda72933a50d09300b9ebe3096f1edf500bb1bc66bae9165100bb3154beeb7de2000b34ee650988efa700b55445371e5cd1400b5bdaf5d1e1eb4f00c709c483fd5bacc00c16c2228293541200c54d6600b9a773c00bfb823c4ea632f800c36b7823f22116400bdacdeae1aa925300c1466ecfc3e52f400bb3f027a1f67a8c00bd7ad7a1363d23100b5fe331c761c9c300b582c1a51b814de00ad23e8cbd5033f2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨317,100804,0xb9f07f1aaeed35100b9fea9181057c070000000000000000000b7429cddce8e8a900b76f911444139c40000000000000000000b10541f82e341d400b1da058eb3ff01900c34ac0fd69de18000bdbca96f60e985e00c19b184f7166a7d00bd0ab73709b5f0200bfbf4546eec56be00bb04431416c752e00bd9974130e6e3b600b78d7ab7597ae8700bb01f9173a79a7c00b3488d222c7b15500b300d9c1fa1ac1400a961cade422d478⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨375,100960,0xb73c6eecb0cb97c000000000000000000000000000000000000b3bc1b4cd9e7072000000000000000000000000000000000000adb6edafa01fa2100bf9a240a635d7aa00bb116a44ffc1a7100bdfdf52721b41e000b948a8c555c894a00bd16d8bfac4b5b500b743285ef4d1c6300bb01cbd3b2de8c100b3eccb2c48065e000b747958af63714900af6c1e05cd1193100af36a0643d961b900a589d6eff27ae10⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨454,101188,0xbd0226b591c4fbd00b754c607d0c921200bb4000788b1047900b5982de051f141600b95bc3e8d1e264e00b38d6d32643e55700b73b75eca841ce700b1218ac660f1ab800b37b0ae9e5fee1d00ab675156d70c34100ab5e7e21e8e5de300a1858a6f612b586⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨313,102319,0xafbd6dc29f79f4700afcb7dfae9aa22a00afd4ba8066fec1200ad08f54742e78b100ad31e6b309fc16900ad493adebc93b7e7aa54e0402c37cd5a00a75e2f37ab70c5500a7cd69ee3a3388500b94631e0a5a353800b3a7f89e0c60eca00b78ebc7d956d9bf00b1f391ea8c8e89000b5a7eb69020d60400afdb056f2764bf100b373276509bd07e00ad5808986e6aba900afa1cf6411ab64b00a908be5893005e600a7992c9ad1308a9009f1c4439a215c1d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨285,103245,0xad124c1c87c16df00ad1a214c5152b950000000000000000000a95a7128798ceb400a98afef59a21a020000000000000000000a3144688b239edb00a3ec3f0e8319b2a00b5918763191c39900b10204e77e4345c00b3e74318eba9cc600af2e2be5491739200b302a96cdc044c400ad1f9590c21d45300afcd77eb6d4889800a9ab4e9841feed500ad1a340d5a3b98500a555e0db8b4cd0a00a515574180e5d37009b6f85d123521ca⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨346,103356,0xa95ce698e44cafa000000000000000000000000000000000000a5dd1d863387e650000000000000000000000000000000000009fd4c18c6a3a8e500b1f011156fc950f00ad3c72353470c4b00b12d383c5c2e4b500ab73733d0dfaa2700af418be427a5e0500a9645573e791c9300ad21ed0f2f7a98700a708ccb230ec0a000a96702df5811a8900a17e41712c5d46f00a15519e47380cc40097a252c0e392506⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨411,103527,0xaf376cb9934b96900a989c51a540a4d900ad79589c090bdb600a7ccfd62c64f1ad00ab90cbe075f2eb200a5b6ab03e8ffb8900a9636e2e986df0700a338b08ebf0ecb100a5a2b48da3bf897009d83d7d35efc891009d89fcbdf1fc0b40093af2fa5b21b58f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨269,104544,0xa1efa644e18763d00a1ff2c16a96b2f800a304aefd5fa0bcc009f23c73ae295954009f4ffe97f12c074009f693036613491c7a977b87a6080f3f60099833832e0c116d0099fb4772c06331400ab899da2a28037100a5eadacd68e14bb00a9d72025cec903200a51b35784e9104100a7eae0c560e354b00a308280a54bd18c00a5a63ad7fc6e01a009f792ce8c7df11b00a1d74ee8874ddf8009b2260d69f83fbe0099e15406b536fe200914780331644a03⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨253,105270,0x9f35096e13e1d1e009f3dba88169be1c00000000000000000009b84401db4814cd009bb92355a64cf180000000000000000000953fa288c9ea2060097166b1125a853100a7e6557cf6894df00a32c6a4c37d760d00a721a12b4c2db0200a15977ca396630300a52e53725db8c56009f43c7c100ba26700a309facffee2c0e009bdc51acfe2afae009f43602e6454e4400977ea546c50e34400974c400e30ec30f008db00fc76f64f7a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨312,105173,0x9b8ec6fbcf39ad7000000000000000000000000000000000000990fa6fbbec5af60000000000000000000000000000000000009313798ee60c1d200a52edbad26b15de009f740463110273c00a369c0bb2fa2f46009dadc0b92b86f7d00a17c99702bb8975009b97194fda6b5e9009f535533dbee70300992c836abfd7cef009ba2b9d83e4c32f0093b76a96071ae3a0093a2ab55a5ab8870089f656969342364⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105178,0xa180474ca3681c8009bd47b58293da0e009fcab65b9fe0fe1009b0e57c6f20da6a009de11c9e7730b4f0097fd2a69fa71f4e009ba6e8c55daa135009569f48c190d0a40097f286a040081df008fcc19d93f4459e008fea67637875ef90085ec1253b74ea2e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105766,0x9519dae81966cee0095227acb5ee25080095283c3a4c07726009148de446d38c6500917a3c13c4a2fef009196247e098339b0089271ef8e2d3edb008b9ca6f39ae8720008d10bbddc2d1b52009dd5d3a58990b3c00991d44afdcb0237009d1585b7b31f542009744fc995002aab009b1dd5a1bb554f600952c0bfb3d725040097e67441421d5f20091a7ae68ed7fb3800950c0437d7b1264008d3ada49285191b008b5bba362440123007f21cf6dfc7093a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106363,0x9141ffa70783eee00914ba42e70f344300000000000000000008d7df5cf2108369008db8ae57bc53233000000000000000000085046e78d314fe90087b06d2fe7e4c70009b0c4c5c9aa763b009544a63718b2bc300993b52d8c3a8c210093702811cbc0282009743dc4ea46219800915241cf9109d54009516303cbd4f1f3008ddf2a046d351fe00913ecff8a15c04500894ac162b2a20850083a33cff4b179710077734c9e5a47122⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106623,0x8d7031188bf93fa00000000000000000000000000000000000089bfefb935b5b0f000000000000000000000000000000000000810614d6ac27c7800972f42cdb696e3600916e8cbf7f97a960095633fefe133439008f9e28c4b7d245d00936ac611a0c5e2c008d78d64d2a7cc52009132fdd5da7c8a70089fd1267674ba20008d4d15825c735e40083f9d884fb1f2d4007b65a9774230c7500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107548,0x9350dfd07ea2c23008d95b56ecda7895009185b81d6bee915008bc32c95769e786008f83e06c94d750a00898ad6974711f05008d356b47b3743b40085d606e61d6d7e400891a92a15d595c8007d3096176901d8a0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110069,0x854b45ff2f61ccc00855d876be897362008567dd879d4c809007fe0c0a6875a53a00814072d55115b4f008167dea212e57fb0073785c0af9bff4d0077cc3b2ee7cae6100793b05a9129b538008f644d2560ec26b0089a8ebc3b5296fc008d8f81dbeda2fe90087c68b5784211db008b76b3e8f0882bb00856ee888c1ec8c700890a247a934bb7d008180c625643a561008356794f3fbe89500796d37e28bc95f90000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113465,0x81239c1402bf4610081332f63782055d00000000000000000007b821f849ec4f91007d0aef0e792dc6f00000000000000000006f1b7d6e3da63ff0073da9375ffc8cd7008b596737ab87e7a00859695af12a35f8008976497e46606440083a25c1d95a35c400874f6b6922a42e500813d8221180b0da0083c89571b73bf1e007d386ae35a6b83a007f3cc35ce07f2e50075789a091f7e9130000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116176,0x7bfd9630cfcbb4c000000000000000000000000000000000000776e0017a17e5690000000000000000000000000000000000006b24537452aa468008737f7f555823f800816b77d6d5e1cd9008549cb53db75b6a007f6c06977a3e97300831f07995ea9ba8007d0a2b0f2bc99cd007f7e106265a38ca0077ed6b80d544243007b18a18f43c9b5c00711bac204f069ac0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118157,0x830c662e67878e8007d36622abb7de980081168cd6733bc6d007b307847f7d880e007dd8a835a970a020077ad41b990d68d2007b2ebfe40f4dd4b0073597e039baf0ba0075a81986b59ed2900675d781153f08ba0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2041520945519788810383845271186037524804910437591311893974493927

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
