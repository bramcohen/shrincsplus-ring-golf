import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,62,30⟩
def factors := Factors.ofNum 4275 5201 4442

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d346b0ea93fffca00d346b0ea93fffca0000000000000000000d546b0ea93fffca00d546b0ea93fffca0000000000000000000d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨53,65538,0xd5d1d25c0d1743b000000000000000000000000000000000000d72f7344fb6faaa000000000000000000000000000000000000d761fdc396112d300d90ee8859a06d3b00d5074375f1a58b400d96998feb3927db00d55f893463301ad00d9e21fb1ccd00d400d5d25411ea4d66d00db408a8dd4f69cb00d731161c910d7eb00dba24019190bb1200d76e1dc4c22abd600dbbdceb143b85e000d1e462eb4f23829000000000000000000000000000000000000d72343c1c2b1c70000000000000000000000000000000000000d77b3d48064eeba000000000000000000000000000000000000d7b9415dce7ff6200d5774c458be7a3600d5496aa65647bc500d5f4e3927e4fdda00d5b7c411d314d3200d74dc7370a88a1300d723961bc14b8e000d7bb3b3df55bea900d77d511de4b9a3c00d91f41486da55de00d7c8a6c14b8f2bc00d91e7e6391a451900d306e5645b22c33⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨150,65538,0xd79fee5e62a964d00d7574a52f390bf500d7c48f122c6ce8e00d7729294684a73800d7d96ebf3b88d5200d77899a70a22a1e00d7cbcb3b21a8ce400d7548d4b344b7db00d768514cbcb91e000d5767398396d70100d36b314a4a1c1ed00cf7b7faeffa436f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69008,0xd5ee3c5783a82c600d5f4e61ee14c3d100d5f9466d65bf09600d52bcb35f319e9e00d543df32f860d1c00d551975b0719cef00cf6976aaf627a2100d18a4cac2efed4500d1fe36b05bf9d3800db86cf7396d89e600d75607d1f9f4c0500db693fa06d5075500d7375f36d23ac8400db3690710263aa900d5fc41af4e77ab000d9da0418abfb0b900d55a4c0b4c78e1500d9129eb3a158d2700d32293b7886d88800d36d9a70f3f0a4200c97c379fba4474800d5eb268e110163300d5f1d0556ea573e00d5f630a3f31840200d52974ffca4d23900d54188fccf940b600d54f4124de4d08b00cf5e9bf9ec411cc00d184df53aa0b91b00d1f8c957d70690d00d914a36af5a2beb00d75417421decde700d90078f0455712700d73594037d88bca00d7ba322659bcb0300d5f92be5dbd0e1e00d752c2d3696ed3a00d557f5d523ac1b000d588f29bec9465100d31fdd0b45f3e7300cfe3723fb97c81f00c96511c06297626⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨616,76210,0xd3e9b1b0a78e3c600d3f0adfda71c4290000000000000000000d3023629242523100d316428345df07a0000000000000000000cd06364bd898e6300cf034ad45eb6be500d9fee2658daa2f000d5afb1814401f7f00d9a95290e54029500d560191fec1855700d944214d8eafa8800d3f57ea1bf0beea00d7afd101072a49d00d3236c45244d29a00d5a28c0e12df0e800cf69d930c43f78f00cdfde8385aa4c6d00c5c416c66402e380000000000000000000d3e2aff513743da00d3e9a3204fff1740000000000000000000d1fa8c341bb01bf00d3113a79721639e0000000000000000000cbe405f9bb6a98000cdf0b66894327ef00d76c14fe03695f000d5aa7ec52af2c4c00d73043cf1032c6700d55ba609063dae200d5d1187635d453f00d3ee6d8bb45d86300d53728606de9e5400d31e5503e3dfcd300d32e7401015100200cf5e669cf4f024300cb638199595ddce00c56d8679624a80b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨489,81417,0xd1975c684af427b000000000000000000000000000000000000cf86f92f739df1a000000000000000000000000000000000000c9b6e87e2d0140600d7ffe41872339b700d3a61ede267644900d78d82a3451239c00d33fc082a9b579800d716581f7f8fdf300d19c9b21778280700d54db910e0afd5c00cfa280c913aa92800d314ce905103fbf00cb84cc5e4a1780700cb3430afb085c6c00c1c2aca0bc89007000000000000000000000000000000000000d18c9f181a7d2af000000000000000000000000000000000000cf78ba6adeeacdf000000000000000000000000000000000000c9845d2a2e6bf2b00d56e7424891dd8d00d39d7194ff282d400d51dd92f4f5ea9900d3389a52d2561e000d391a9545e338cb00d191cddfaaa6b8c00d1e438a923dae7a00cf93f07ea3c62b100cf93c3c21e7192c00cb68addde09437900c7b206b963e216800c16928c602b69a8⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨433,85643,0xd334a4cb5aaf3c900d1503e03952566e00d1c88f056badc2e00cfde8ff5e9893e700d12b5dcab5e73e300cf199d4986756fb00cf4933f35e5194f00cbed8a6415e7c3600cbd9b3222ae4ebc00c7349741c39ff8600c3eab8db3144e0900bd2d477b04e69e3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨298,89467,0xcb4b2e19fd6cf5500cb552532e1d456000cb5bb0afbb8375200c7ae34ff89b6c6200c7f3ff29bdc1d0300c90de187af7d30d7abfe8e57cb50f31100c321ced79e6ac4800c381559f238bb8d00d32e2c762f06fe900cde01628f0b01df00d1a60f125da0a9300cd4394c91df2f7e00d10088147ca331100cb60262f5c3c64800cdfa58f1e955eec00c91a7f6dc71caf300cb2fd834ac78b0500c3bbcc266fa4fd200c30992a7595804b00b9b75f125496c0600cb4bff09ec1d2b900cb55f622d0848c300cb5c819faa33ab600c7afba0976212b900c7f58433aa2c35b00c90ea40ca5b26397abff217fda004e6600c32351bd7d1d79200c382d885023e6d700d1854611e97602700cde11663fb7549500d111845ccc86c8500cd4443f94df031e00cf4e373259c8e7200cb60f71f4aec9ac00cd4d394fd8d72dc00c91b41f2bd51e2000c9994cc37ae0f7500c3bd4f0c4e57b1b00c161f33bd6bc1bf00b9bbc7b398be936⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨409,92295,0xc792da32cdd64e400c79e4ffe49583210000000000000000000c50f0d58659c63800c53793171adb7450000000000000000000bd9e9d4726aae0400bf900b0965bb36000cf87b7eda1f86ef00cb33446dca16d6500cf0943db33b2dcb00c9912ea1701fa7100cd38c48dcc7fbea00c7a6497e03ea4c400cb316ea00e181cb00c552914816f35fe00c78c962977fd83c00c1193a375bbc16700bf7305c862fa41d00b72562d113ef11f0000000000000000000c794937efb7060400c7a00e1f5e7e6450000000000000000000c5103abb50f27d500c538d012453eeb10000000000000000000bd9befffa6277df00bf9112cd9ac0bd900cdf9bd66bb5207100cb348e4d8eb17ef00cd589a6e521334300c992da8e450909500cb98224dfc2046700c7a80ae9caeaef800c991b79ee06f08000c553d82897718a700c7082c6fa18726700c119e290faa760500bdf21256e565aec00b715a512aa4a336⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨463,93503,0xc3f1717b5cbf49d000000000000000000000000000000000000c16a91ab437fb23000000000000000000000000000000000000bb62b1fd940916d00cbe1aa342c6ecd500c777cd4000a578f00cb428ebe0ff5f1b00c5e5a99fc0308e000c9798b69ad4e0da00c3fc57b6ff8d94900c7718e9456ed36400c195738c8ce90cf00c3e81611187eed200bd319df357a28f200bbca9eed051830d00b35042cea3d8143000000000000000000000000000000000000c3fe056a1f4688b000000000000000000000000000000000000c1756b2e09f0e15000000000000000000000000000000000000bb7573a23c8ae1e00cf115158c3068fd00c7809dcaca7613c00cd6e110f230d16600c5f10c46bccba2900cbac787fc6767d100c5047a427c4e03200c9a367d7c946e5700c1a06796adce69100c714f6258b6a66200bd3c3492e134a8500bf043dd676d80e100b348ac506c814fc⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨971,93949,0xcb4a30a78794c5200c3d9360cd6465d800c9b804249b6365e00c330a07074f455d00c7ff3fd46bb2ee200c13d20a13588fb600c5ec471d3cf8ff800bdeb314d1aab63a00c335f7a1946bf7500b94641b30f1931700bb231b859aa2bab00af889d01bf8d461⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨592,99680,0xbd9200bb969551c00bd9ec2dee1162d300bda723f9feefa8e00b9ebd9d8e16ba3100bb1bc18b4b0ea4100bb314fb571592e800b34ee3460e6b59b00b5543aaedd8219300b5bda34c786d24000c709c21bbf2936600c16c1ebcdeed2aa00c54d62bc51c9acb00bfb81f3f1306fc700c36b74165cce94500bdacd96c3f9d40800c1466a636fce0ed00bb3efd569283b5400bd7ad050ab5c2a900b5fe261baa71ca700b582be0271827fe00ad23e460e523b66⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨318,100804,0xb9f0720449c7f2a00b9fe9bdc71068d90000000000000000000b74290e45dcbe6300b76f848c6b2f2ec0000000000000000000b104fb44ff27d5f00b1d9e9575f6ea4c00c34abaa385f73da00bdbca09437ed93900c19b0fc81776ef700bd0ab16adbaa16100bfbf3acef09d19000bb043c697161ca300bd9968c0921d9bf00b78d6dd27e46d7300bb01efc188eaaaa00b3487d2b029b6af00b300935613d4c3600a96159829335756⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨375,100962,0xb73c62414255d45000000000000000000000000000000000000b3bc01e7ae8a732000000000000000000000000000000000000adb67fba5ec7afc00bf9a1c534dc399800bb1162ee2945ab300bdfde9395ed9e6400b9489e4f4a4d7c800bd16d0806312d9d00b7431b91bcfad0500bb01c1d84dc36fe00b3ecb0c4ec1154d00b74782822b4323200af6bf858bae455300af364eed9b156fe00a5897078ce28bb9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨455,101190,0xbd021c9725e0f5f00b754b57a91684b600bb3ff17981f97cf00b598169a514a99800b95bafc9ad6dd2b00b38d50c078718d400b73b5e2d7b9a98d00b1216da277af0bc00b37ade758326a2e00ab66edc80d9456700ab5e0cde5ada3b000a184a00ee701c09⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨314,102324,0xafbd2cb044494a900afcb3be6e0c883700afd477c321bc0c900ad08b5b3af2e81500ad31a300958b9a600ad48f4d33a102957aa54d3a098d716d300a75d9a17322cb0300a7ccb5fc236577e00b9461a3bac2fd9a00b3a7d1fc9d932e200b78e9956295974d00b1f35b89bd3729000b5a7bbc3b6a635400afdac23e958608600b372ede13b4d10100ad57c10f8378a5100afa161da5e3bd4c00a9085af1464885b00a7981156bfa5e9a009f1b4e01250d3ea⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨287,103254,0xad11fe233aad7b600ad19d26141150f80000000000000000000a959dd124e27b1f00a98a6306edd19860000000000000000000a3130fe01d0cb5d00a3eae46efb9cc3c00b59149610838aba00b101d52b7b4cedf00b3e6e988f136ed700af2de9fec759bea00b3026e881da1feb00ad1f45fed37681500afccefaa49bd7a200a9aaad88668c0fd00ad19bbdc4e8d75100a555141aa42ad7800a513fe5643a8504009b6d31094e1ff5b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨349,103371,0xa95c2f4b3bb4a6b000000000000000000000000000000000000a5dbbf889eada260000000000000000000000000000000000009fd1a494ac2e1a500b1ef748de130f7000ad3bfde2e802ac000b12cca3db7acc3e00ab72d62cf1d26f700af40ff49fb5199200a9639c8bb85110800ad214f5b16ae77000a708171e1766d1000a965f4f871c87ca00a17c8163629f15400a15232edc6c0da800979dbadf0841e6c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨420,103552,0xaf36a764766f94a00a988a99aa36aed800ad78496ae8f442000a7cb85a15447ac700ab8f78bd06e0ac500a5b4f8ece706a0d00a961fa4bb18bdc100a3370f7a3701eca00a5a0473f8df9a42009d7fd8a921a15f3009d83abf08fc48e30093a526317b4c870⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨281,104594,0xa1ebc203c5d4ede00a1fb387934f583300a302b02351d515d009f2061fa1eeab88009f4c5e5ce0d66a0009f656e6082c67507a9770b85a3f5321100997b922d766779c0099f264b2f9c2dc100ab87bcc9b29c8f700a5e82c3bf3a9a9e00a9d490f1c6f51d700a5197336222f52400a7e7b58a8f6088300a30625c0814c90e00a5a2cae8c3f7ad6009f7555bfe1596ba00a1d19e7ba797ab2009b1d8e8b320994d0099d1fbdb5c64850009139cd8bf8de62c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨262,105366,0x9f31215bc0bb636009f39c402c9794c500000000000000000009b7d3c7f73879c4009bb1b2af7528e99000000000000000000095343d55f174d1400970e44e2dd7d31500a7e29f0b9e5d56c00a329c6571a5c13000a71f14cb93dcc0e00a155fa997c07cf400a52b253eab3ac0c009f3fc742af75c2d00a3067b62ac7b0ac009bd499ad8df9165009f3d7acc06ff27500977513dd70603b100973e953ff18680a008d99b9ec66656fb⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨323,105322,0x9b8777bd6ca632e0000000000000000000000000000000000009908f2b98aac5fc00000000000000000000000000000000000093073584241710400a52b5b0c3f4bbfe009f6f21aaf046d7700a364f36aae5ad22009da74a029bb574c00a1769f14347cc08009b8fb4928a805b2009f4ccb10fa09d2e0099257a5833ab47e009b97efd0975c5940093a74f7fdb30ae800938baaea44bdadb0089d6b150de9eeb3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105384,0xa179f2d2207a6fb009bcbcf684782fe0009fc21ad96d42cc8009b08a66b2bb55d7009dd6895af135b080097f05af5fea8a54009b9b9ab80f0e8d100955e364be2189f20097e0d323c0de075008fb49305e41d854008fca498789a8d1d0085c2ce15f606279⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106029,0x951d3a4b63c8da6009525a2a2042af6400952b3efecc939ac009153987179aa2760091835c3c63cf3a600919e5cdc196e3870089a8f5f1b7ba4c0008bd00453eef1308008d270542f99e450009dd99deae3e9c1a00991f655acf8bf30009d179c8172d6ac3009747463c601be76009b2026f9e9fd4f100952ef63312683b00097eba31523d9ffc0091af551b97185cf009512dfc95f59f6c008d4efc5610b4a20008bfc10899941d3e008350847c2f30b9a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106249,0x91571ec1cce81cb009160c114e37edb300000000000000000008da99daa4b4ee20008de4103bec030e300000000000000000008708715314a0f1000891df20968aa3da009b18e972bbea98c00955410f602c6cf500994afacd41c219e009382e7a1a575071009756193218616f20091675bc4fc7267e009529d393b77c8f4008f0529689600f7a0091640d468d57d57008991312edd96bf50087cc8c432844637007b4d5228a39f6c7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106048,0x8d94ba40bcf3dd70000000000000000000000000000000000008b055d6cc7f93d00000000000000000000000000000000000008324cbf846ed3390097429171aead6b90091865611e046f1500957ce026b07373b008fbd5ee44580e2500938aadf7d2ba2b1008d9daea516e6dae009157672ba382fb5008b24e11206c7674008d8da0f6fd22bef00855cff878be6fd6007fefe1dba8f24d60073cc8d70fb7a5a0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106436,0x9370990fa23b0bc008dbd5364b455bb40091b01419e5388fc008bf71fe81b4c4a8008fb7a347dd0a2760089c5f9cef183f19008d6cc5a59c2cb92008721ba61a81f99900896e0fefc67bacd007f585d2624ee5bf0077bc4c3850a47d400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108441,0x8597f6949204eb40085acf3f9a4955550085b8d668a35b9e6008154eb1515ed2dd0081b7a1f176b0afb0081e83b4307390c60075a982a7689245a007b042ae9c83ebfb007b64299cd4330d4008f960bc187049db0089e6be1d07bf833008dcfd1fe2e3e54d00890a34da3f88b7a008bc0df6f3075ad70085c0ef76152a5730089524126c54c260008303778b35547db0085085350ab2d150007b9cea046e6c8240000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111199,0x8185cc9eaf113c80081986a074f1a19b00000000000000000007d3d82e595dda1c007d9c4f4c4baf69a00000000000000000007140832fcd9779200770c46d7e5f0b07008b9f3c309b819f10085ec796fa0af9c30089cd5b2810d2226008505200a1c361430087af485187844500081a4c3d8b28ff8b00853d0862f005383007dd6bcd9a2b804e00810d3d7742180340077a9c8be1fc87b00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113140,0x7d75d4b82a41383000000000000000000000000000000000000794df2e609cec9d0000000000000000000000000000000000006d4a809ed1726fb008791b08edfa84290081d8e06e6bff5040085b6a0081d15ba9007fec678f7345539008392a620f93c643007d8428e40cfcaaa00812526e7cb956fb0079a36425dba137a007d01b34521ea073007340b7fb04691810000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114441,0x8377a7aa1db6017007db80acfd42563500819503ca4559ba1007bc3accd95aaaa3007f6cd59ad14a60c00795a3edec8ab265007d0040c49c6244600754cd6bb624332c0077999619e176cc700698b1ba9cc0737f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 429491541512454644923965388683384792278691865558620179797837238

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
