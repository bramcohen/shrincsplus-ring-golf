import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,29,29⟩
def factors := Factors.ofNum 5476 10506 6188

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d549f515adbeea8000000000000000000000000000000000000d749f515adbeea8000000000000000000000000000000000000d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨674,65538,0xd76bd53433fdeb600d74219585bcdc7200d7e595619f954e900d7adf96c8815e9700d9436c4af031d3400d91ce69c689ae4d00d9acb5735d3195a00d973ad472db9e6900db14026cdbc271700d9b885a81d9501600db0866876ffaeca00d1b625a4dd904c6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨460,65538,0xd95a900a86dbb3d00d95d15421a2d0b800d95ebd04b21fbc900d91bc0fd4425ae100d928e4aa041d3c300d930613d79bd6af00d303066e7a1303800d57cc37532c47ff00d70290abc03674500dd63849373db38800d9468a57a0d22e400dd80576c5d8e4be00d95e73ed6cbdf4d00dd8d6d4af898fb300d95fddb9290457700dd78a210f99e24f00d935216e38a367900dd14a823218f42800d72c4b3d9ce73fb00d5be6875277b89a00cd138821f7955b400d95bf5bab08303300d95e7af243d45ae00d96022b4dbc70bf00d91d1af0b66be6300d92a3e9d766374700d931bb30ec03a3200d30b389ba19524800d580dc8bc68590800d7049d370a16fca00dbf788ab3cc807a00d947b7936b5694500dd1096dac96fd0a00d95fc41fa7db94700dd1a60b0a74b77200d961436952aba6e00dd0c66a9ae904ff00d9367b61aae99fd00db8a45182804f3700d72e57c8e6c7c8000d52cf0566aa25af00cd1baa94c3fb1e4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨360,69821,0xd7aa7bf017a4c5d00d7aef8d4e3fcf130000000000000000000d5f552a5a94dbde00d70a6b1124d55070000000000000000000cf85a0f86c5847700d1d6d2f0e44396300dd5f014df6b011d00d93250e88fb780600dd3fb9df2a8efae00d91236406d4f80e00dd0c61827521b4a00d7b20cf7d2bbd0500db884d142a710ff00d714a85f72d1bed00d99744457c7ac6b00d35c3af919dc8fc00d16f5a90f86bda300c90b933e8df77740000000000000000000d7ae365828b3c1d00d7b2b75fb5f113c0000000000000000000d5fa5f31bca146e00d70cff3544c34b50000000000000000000cf909d1defc0b9600d1dd9426b7fb4e000dbf64b814a2646000d934b312aa8fce600dbcb13a40e19f7d00d9146fdc2fc67f100db82a48ed81d16200d7b5ce53f708ab100db1bfcca56856b000d717455054c533500d927cbde335e76900d35ffe759e48ecd00d104191a01d726d00c902524fa8b0008⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨343,77899,0xd5742f88ad60c86000000000000000000000000000000000000d36f7e69b7b3a6b000000000000000000000000000000000000cd3e3670734122a00dba5ce59a5b398f00d761ef13bdfbc5c00db559e2ceba0c7200d717ada761ace8c00d9f269511ea088600d5786fc9541e59f00d93450d8683928900d3878ef056fe49600d5ffd806bf6a65000cf4d2d117b2c7be00cd85e478064379c00c3e43e87df1bca4000000000000000000000000000000000000d579002c0eb7764000000000000000000000000000000000000d3746f0e807aedb000000000000000000000000000000000000cd43b35d23cd32300db3013933edf1a200d7663bb4e24cf3900d9eec6bcebc05f600d71b298127a5c6600d96a562f2af40fe00d57d48c3ad622a800d7c30f3a9db1ccb00d38caa6ab10026c00d578b7fcb0655bf00cf51265a6e22d3b00cd199018a38baac00c3d8581dab8c35d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨555,84023,0xd90e9d2fc4d73a300d534c9c1fedca7300d7963c55d1e824500d3bf3ae9fe2b29300d70d08d0ab9c10600d30abe5bfe960ed00d526bfa4b2df2b000cfd1612d9ac02fb00d192a3ae314633700c9ec01bc8346f5a00c902bc8a985921900bf55384f9773e80⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨616,89063,0xcf2a3aabeaf034b00cf33ab0e7e9a89500cf39de11b8255d100cb68ffd50e3a48900cbaace91d20bbd800cbd04d9c5870fbf38c315b14feddab2000c59aaa7caaeddfa00c7197c2dd21bcaa00d713504527c8b7100d1b663f7b1325a600d5814f83141f98500d1279ffb709e6ad00d3d218ec225d3ee00cf3e174a4f1729000d1c1eb1e15c846a00cbe818d169059f100cdee14e70c8114000c748173de3ed6b800c514a04af68136200bb86514bbbcb68600cf2cb89c84b55f800cf3628ff185fb4100cf3c5c0251ea87d00cb6d9baf9d98a9a00cbaf6a6c616a1e800cbd4e976e7cf5cf38c32ed785361104c00c5a2d06364cf50300c71d8f212f0c82e00d7167285aa6816600d1b9538d4e0b9fe00d5882e1900aacd600d129ae95ff4433a00d3dd14d69098a0400cf40953ae8dc53c00d1d1cd80acf31ac00cbecb4abf86400200cf07713d94c5b4d00c74c2a3140de23b00c520fddebc5233000bb91c651424cb79⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨672,92902,0xcb4fa4faaf9201b00cb5a2450707dd450000000000000000000c79818a15923a6800c7e0efb1157bed70000000000000000000bf9344aa61647c900c1f3d93504403c400d357d049a9971d400cf0d105200b042e00d1ccd46f511892100cd5aabaf574c10400d109ec4bb132c5a00cb6173a54745c9d00cdf21b58403cb9900c908c8edbb9f55f00cb25b80c59975e600c3768d4dd17f16500c13c46b77196a9100b7bb7d50fd2592c0000000000000000000cb558bf5bf7c5c400cb601a0c17e97e30000000000000000000c7a2394e46e374d00c7eb6ef4e8d377b0000000000000000000bfc21f4e085d77f00c3041048c95d53700d35cc480ebdbd7700cf10eab57955aef00d1d69538b6ca9a200cd5fe7bdab1fa0700d110ec9dd74c0d200cb67736de62bd7600cf01f74413af0d800c90e26929929bb500cb357e86b2fb15600c38175971dbfff900c14bbe4c689292600b7cf87c77f37aa3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨712,94940,0xc77a5a4697cd4c6000000000000000000000000000000000000c3eee0c4edb8f29000000000000000000000000000000000000bd3be74e41cca2500cf8c3806edfbe0500cb334a10bfa64dd00cf0422b22f5603d00c983dfd579fafdd00cd2693299dd8f7000c783cf89ceb919600cb112cbce710c7f00c51bf7a22e7230400c744e1640b72b5f00bf5930da962fd9900bd5a68dfc2db0d400b3987c20544e499000000000000000000000000000000000000c784f844b56b32f000000000000000000000000000000000000c500a9616225050000000000000000000000000000000000000bd61ba986eda7b600cf928c7317a69ff00cb3a664ad6ca27500cf0a08495976c5200c98d67e4055600400cd2e9dd60e8a86e00c78e8b324dacc2000cb1adc43c56346c00c525948891279fa00c7550517d3a9d9400bf6c8919e43d84000bd6c2d32638209e00b3b761c060ce291⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨943,96016,0xcf87f3320e2e5c800c7640953733557a00cdfc84f010cacdb00c5bcd2f72110bc700cd1b2eb378ec91000c3b5fa29b73204100c9fdce92163e83800c12fe4e1be45be700c71864cd4c75e2000bb1a5ce2cbad3c600bd1b8299bd7d09a00af6e2b0a8cb3a2f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1379,97036,0xbfa277647a496c000bfb1f6f42ee85c200bfbc24bc12420bc00bbc8eca9442cb5a00bd0f6f4b0c020b600bd27eb7dd5018cb00b39e9e4c85a0a8100b5eef25f28d588a00b74ee17bf1868d100c7f5007a9c2c9fa00c38108a74f317fb00c740ca46c623fde00c1d8373a7a5fae400c55d903f4a17d8f00bfc31409219f13100c32f1e882f6e22700bd377510c1b21b300bf30e8940637d7100b7845ff706506f400b579fe58287630e00abeb4cddcc11c3100bfa277647a496c000bfb1f6f42ee85c200bfbc24bc12420bc00bbc8eca9442cb5a00bd0f6f4b0c020b600bd27eb7dd5018cb00b39e9e4c85a0a8100b5eef25f28d588a00b74ee17bf1868d100c7f5007a9c2c9fa00c38108a74f317fb00c740ca46c623fde00c1d8373a7a5fae400c55d903f4a17d8f00bfc31409219f13100c32f1e882f6e22700bd377510c1b21b300bf30e8940637d7100b7845ff706506f400b579fe58287630e00abeb4cddcc11c31⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨578,97870,0xbbb86fcb3ff15d900bbc806afec03d6f0000000000000000000b7f7ef685a6fb4b00b92af30cbc4e1780000000000000000000b110d493edacfde00b32ef4f0e60345e00c5069b8d07479ce00bf92255b5c390f800c34dc55b66e654600bde9cf09571019800c16aa89c190272f00bbd2e81a2c13f8c00bf409077a66fef900b94a5657839557100bb671d365101f6400b3c03a3d5cd339000b196283047d316400a90da78e7a978060000000000000000000bbb86fcb3ff15d900bbc806afec03d6f0000000000000000000b7f7ef685a6fb4b00b92af30cbc4e1780000000000000000000b110d493edacfde00b32ef4f0e60345e00c5069b8d07479ce00bf92255b5c390f800c34dc55b66e654600bde9cf09571019800c16aa89c190272f00bbd2e81a2c13f8c00bf409077a66fef900b94a5657839557100bb671d365101f6400b3c03a3d5cd339000b196283047d316400a90da78e7a97806⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨619,97871,0xb7df4e7a0ceb3ce000000000000000000000000000000000000b52e545de973d8e000000000000000000000000000000000000ad9abfc47ed4dc400c1117dd5eceacc200bba2ceda92decdd00bf5c3ec87dbf3bc00b9ffd3cc6cfce6600bd7d026c714a8fe00b7ec7038e2bce2500bb561a0dedb9e9900b55ce0e5fd0559700b78bb3e26bd5f2400afa2febb389962900adb5f7a5573e59600a3ffcda9211712f000000000000000000000000000000000000b7df4e7a0ceb3ce000000000000000000000000000000000000b52e545de973d8e000000000000000000000000000000000000ad9abfc47ed4dc400c1117dd5eceacc200bba2ceda92decdd00bf5c3ec87dbf3bc00b9ffd3cc6cfce6600bd7d026c714a8fe00b7ec7038e2bce2500bb561a0dedb9e9900b55ce0e5fd0559700b78bb3e26bd5f2400afa2febb389962900adb5f7a5573e59600a3ffcda9211712f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨773,97702,0xbd1e7970387c84600b7b703170d294dc00bb6d3b44a6f6b3f00b70c823993e5fc400b98f01f1c5e485200b500ec53799d7e800b7610762ff162b600b158b1895d9aa2000b380e713b6cc71d00ab33488e4c0dc1b00a98e00d8d110500009f849b815a2ea4b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨403,121813,0xb1ffb77d9d2db0200b30ab874d66aa9b00b311dabf7552ea700adacaa756fc67e200af01e459ce85b5a00af1ab61b90594c338a3dc6eed72c0b6f00a756ab357e01f9f00a7d5d6a186c2cb500bd5599f8978980600b782c843de5756600bb5c4850362a38100b577ecb9e22307600b92a5feddb14dc900b316b6fcf05deef00b595117b9bf3d6700af2a75f9543c87e00b13954ea6e1fb7600a911d568fb93c6b00a5ee71299b29e51009be073fe1da5a7d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,118610,0xadeef4374660fd000af018998483d9760000000000000000000a9bab98a34add4800ab0b9a4c632915a0000000000000000000a151446146c16a600a39b7457e6a29ee00b9305bd13c743d100b359673be617b1e00b73e7cf4e8e12e900b158ea79262f8cf00b519a0f57437c5900af0892d38f58acb00b192382335097c800ab2a8aa4699392a00ad62ff34df7d40200a535c43d22d525500a316b7df9601b7000990f84404e0c102⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨320,116805,0xa9f9ee533cfd344000000000000000000000000000000000000a5fc48f77b7ec380000000000000000000000000000000000009dfc3ec5d062c1600b51e80ee189666300af450dff60ba2a100b330e8b623dde2a00ad4ae0c52d0870e00b11416f5e23d88800ab04dc64b19fbea00ad96f60fa759d9600a72a9a258f0c8bb00a97ac2a79b2d8ff00a117f0bb0884a59009f2c638b56ddad00093ec6f27c3f1958⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨353,115877,0xb1192fa5cada9ae00ab3db2a182fa0bc00af2d8b2867232ac00a945f70806851ab00ad12d38f17a0b7c00a701f05fe96498700a99252b38f5972000a318813aa751f1500a5648622ca8e6bc009b78f4c58515661009b12562066820a4008f4f1492ba9c5dd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨312,116396,0xa1c99d48b0da3a500a1dbde88e98fcbf00a1e7dbcad53a3ef009d897155ed04e2c009dd8c5e0cea8ba2009f02fcb44d45e133893ae9e3929e1a2500973a3a613120f4f0097aeeae077cbbe200ad196d69b1b490100a73ab5a3886c77700ab2b67d51238c8400a53f63ecb87232400a90bf83096c137800a1f006db5d8b7d500a5788c59a6cd8e9009f115424b91583800a1274f28fa60de20097f65517fda53630095c6a05c96666fd008bbb320e100dbc8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨256,117113,0x9dc789fd74cf6cc009dd915d9f9465d600000000000000000009999cdb114133f00099ee43e4c0775cf000000000000000000091389bda7aec73100937b548cc926fb800a9160fd1ba7035a00a333d362aaaa91900a7267be3d20affc00a137624379433dd00a50803ea7035313009de558642481d6a00a17c5ad0e53f835009b13626c62a8758009d4ff49f8829ed200951d1c8cf1beb7d00930b0a6c3400f180087fa55222b52b04⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨285,117086,0x99d8bd86586997d00000000000000000000000000000000000095d98196b6001f10000000000000000000000000000000000008dda74e4cedf1d700a514337540f34f5009f2fee5bfb79e1200a3252f60b1eba14009d34bfe4a1fc09f00a109194249150bc0099e6e33022482be009d854983b560c970097157f28cc43c980099683599a46e31300910329fb1c6fa12008f219c9d6cc9d810083cdb5ed5252d26⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117010,0xa116cbd4e355be1009b30caa80a628a9009f28179071c6f48009935d1775619a84009d0b7fb31a26a5f0095e6ac2af8dbca3009983f5c5e4d6be80093069de1ea5ccda009554db506480a8f008b612055c547847008b00243f5f21424007f36cb5be5e7c90⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117646,0x91b8a4ea363233a0091c9219df4a69320091d4224d2a220cf008d81b8270fc273c008dc95ae27ac4225008df1da261f3d7be0083d4c944e2b8ef0008740a75a1cc30380087a696dd199a9e9009d1883a4529cd24009731f9664c3849a009b2754cde41602a00953360232b73de200990640164e7f31e0091db6b991a749b300956e27cf2d8c9aa008f05a6bc371601a009120a308ebc97b30087e73dd26f8b03b0085a7647f691337f007bad6ecb5305139⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117989,0x8dbb44d33ea44e5008dcb81d446984c60000000000000000000899893fd8e372090089e6cf43f7f732900000000000000000008148c8ccf0c6dca00838d76df18cf17200991347578a7f99e00932be2b524c9f54009721934ad59e8d200912d7dd0355b868009502cde0abd2239008dd6b34eff52d75009174c3dbf73258b008b0d222bf651ee9008d4d448c5501f4b00851f0007cb6014b008301682468302550077fd76d82c0b185⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117413,0x89c8479c754fa2d00000000000000000000000000000000000085ce53df009813b0000000000000000000000000000000000007d99b802154aa3500950c9abb4612289008f24c7db398c1f900931c2e4706df7b2008d289d8902557a1009100f04aac17bb10089d55f6c57e350b008d7a25436d1e7de00870d7c0f447bd1900896094ad1f8c00a007ff98080085cb14007d64a336ab6800b006d9844ed3c979c6⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116958,0x91057b47ce4ec40008b1d234dfb07713008f1564b13d4dc2700892191f342d7b63008bf5435981d293f0085c7513011e709900896adfeb1c6dc6b0081e78f46a10a38c008538b65da11f7280079e8a335504b40d0073528520a40a58e00652e47202a8cdd9⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117803,0x8174c54234aaedd008189d2879eda475008195bdf3dc08bf6007d14c53764ab28d007d67d4599c077a0007d90b896e3770c1007130af83eb675e3007571dd8ff07c8bb0075fa140159ef92f008bf988daf5d76f2008712c5d28833851008b08d890a2b73900085125403243c0ec0087d013d8244c66d00819ddd21532c4d5008539ce8505f10b1007daa8deb3222e79007fb5e6140430b460077254d9802881f200693ca5d0fe1b1a600000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119311,0x7d53aa3ea591613007d656288468f842000000000000000000077f27fffdd43ca10079482bd9014f69b00000000000000000006bcb011562f57a400717d64cb313cc600087d68396e9b955c0081fca949316e5750085e6544549f5f8b007ff4437227a7b9a0083a39306aab3482007d711ffade91efd00811b67b3177c566007978cceeb71f4e8007bb4db76445238e00732e809d71c04530000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120251,0x793b6985279cc060000000000000000000000000000000000007500a041e8645f400000000000000000000000000000000000067d94f923722ae30083aae6f92ff3a56007dcbef7f1bd297a0081b6011779d7142007bc1035c2e51bda007f778a7ee4faf180079487e66cff6fa0007bfc95ab0b5be20007546f61e8d2533800779bad286056cdd006dc7f28b9f504da0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120915,0x7f7d9ef53aa67e100799a28e01bb894b007d84f915fd82c2d00778d4cce8a2d8a6007b49a131ea59d9800751ce57304621a50077b1f7d67b07a09006ffa4c2ee25801c00734416ca0fdf2be00651aea8659c7cd50000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3197255975157587736790440871472492708598100507207949340084703

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
