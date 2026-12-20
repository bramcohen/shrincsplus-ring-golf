import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,33,28⟩
def factors := Factors.ofNum 5314 9934 5998

private def p28 : Recipe := ⟨0,65537,0xd185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨484,65538,0xd7c14adb250f55e00d7c2ac246d3addd00d7c3942bac7e73f00d7f5dbac95f878100d900719aab9073200d9039602831703500d728eb079dd87be00d781e3ed432f65600d7b22e1d080a2a700db283cf8fb3fd5200d71dc5efd40246900db7c7428bfe076400d76d9b1880aeb7e00dbdcfd1cbec67b100d7c4323ffba8f3900dd1e37b66213a1400d9059474efb11a700dd33683e5a6bb3600d7cfbbdfde6391000dba3b848cdac2e200cfe16f8fa0b840f00d7c2d404e6d851000d7c4354e2f03d8e00d7c51d556e476ef00d7f7c042ae3522000d90163e5b7aec8200d904884d8f3558300d72b1017c5fe55100d78408fd6b553e900d7b4532d303003a00d988953165d5a2500d71eac8667e3a1000d9f89d203ef616400d76ecc2bfb748be00db3ca70580e094600d7c5bb69bd71eea00db7c5bd04fc7a0e00d90686bffbcf6f700db964cd7c89fb4600d7d1e0f006896a200db00ab48079b57500d100b637a76e66a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨643,65538,0xd7b2831ec75828700d7b53dc3b9b6cf90000000000000000000d74c4f70b94c56f00d758354e8a8ead60000000000000000000d3372828b88878f00d3e639d71a4de6d00dbfffb14ce3fbbe00d7cf34a773fc06d00dd0676dd75e5d8100d7d601b9396fb9600dbfd27dc39ff4d400d7b71b39b4184ad00dbbf0b94867728c00d75fdbf95d0cf5100db2c88b049a9f0100d532ba1bbe4947600d50f79f1a2452a700cbd91d83f9f94260000000000000000000d7b5d8599ff3f0000d7b89544737c9980000000000000000000d74f36c43dde60300d75b26586d9b8540000000000000000000d33d36e34b5bb5500d3ecf1b097f454d00db57e4cc7da135c00d7d25f5ee471f9c00db615612837d61e00d7d95d2960d3fe500db577f3e055762700d7ba7446dc1c66e00db2e915e46e1a1c00d762d32d02d3b4100d9969add272dcea00d53649c8e9df9e400d35d9a181b8f6e600cb8e1101b01bcfc⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨365,72053,0xd5e872622207ef9000000000000000000000000000000000000d51f089ca5debb0000000000000000000000000000000000000cfbfc78808902a800dbb2ae30e091e7000d7772d4e680ef2f00db7f0dfbf6003e600d74468237b5adb200db35bbc5a8dcfeb00d5ec696564894e700d9b2dde9f54edee00d52bc1eeb35540c00d7b0e75cb80c65e00d15ffb166f9e7b900d115fabf4fdd42c00c754c017471553f000000000000000000000000000000000000d5edeb81cecd7e2000000000000000000000000000000000000d521f924184a1ef000000000000000000000000000000000000cfbb2c3441cfcdd00db26b6662822f1600d77b3dffd7f813400db04a72d17c98bd00d747ff37fe772a100d9a6f05bec7f54800d5f1e9b1489224b00d92a62e1415ddbc00d52ec8db11d959600d729dc48082f1f000d15e9efea26266f00cf6dc821a9222e800c73c6d258d9d7e5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨470,79396,0xd947bbecef2b60c00d594af7ab0279c400d905815c265e2f600d5390ca0c4c8e5e00d776821f96e3d8e00d399c6d49ef1cf400d5c68f73e98289d00d19a6e56d3a903800d36fade9e6874fb00cd402258e50892500cb36a51b9cf809c00c305b8689fc5853⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨520,85156,0xd107b80b914a68100d10ef818109c1af00d113bb1801ef29b00cd76eaff6e23d9300cdb0f498c09108f00cdd20640fc5bc1440c5639ba1bd9e4c100c90992ee07b46ba00c96cac7a7379ead00d79d13cd25a86ee00d34ec620b3eacd100d72fd800b22d8c700d1dd1736530d86300d5892a040d2366400d116f99714e7e5b00d3a1bb74316dde200cde702419e418be00d115372b8f391bc00c9a952da68a178400c77df89429a30d500bf1e143bd42fb8000d108601590471d000d10fa0220f98d0000d114632200ebdec00cd7845d9edfbc3e00cdb24f734068f3b00cdd3611b7c33ac040c56d98fd14a80fb00c90b2d8dcb97d1f00c96e471a375d51200d71b5324e986c5f00d34f7618e8d715100d5a323f7d308e5700d1de1a51bad074500d5107984cc0aff800d117a1a113e49ab00d3241e7b15be65e00cde85d1c1e1976a00cf8af4753432ff100c9aaed7a2c84de900c70b4edb1608d8900bf2227552c3f548⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨611,89299,0xcd4ce614299033600cd55c35a05b5d2f0000000000000000000c9d5da9841d692400cb0d5034bef33620000000000000000000c3074b9bd6a2a7d00c5450fc4d25b8b400d52514056b309e900cfd227b971ece5300d39ac47baba8f9400cf3bb68cfaa95df00d1f853edac2a60400cd5bec79db0352100d10160cfffa37d900cb2432789e6fc7a00cd5cc4be05ceed000c5e6efc8bfa6fe300c3b838af99315f900bb4330be3755f390000000000000000000cd4e908cc67147100cd5771b56c4fd7c0000000000000000000c9d8d2c1577c82200cb0eda30a310b490000000000000000000c30d6360522e7b900c54809a40ecf75a00d393629e752c8e000cfd42cac6b73fd500d31c58be2f7339b00cf3d21a09fc2db800d15e986294b693800cd5d9d7affaa6a500cf687a2abfc7ada00cb25c5472523f5600cbee01d1de4d64000c5ea371000c08b500c33810f4d92adbc00bb4467ccd33d651⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨650,91602,0xc99b3dbefc0b161000000000000000000000000000000000000c72c91330a186e6000000000000000000000000000000000000bfa4e396062244000d17a05fbac7f33000cd29891c158a73300d1025449cd612ee00cb88bc1b5d4af1c00cf34c969baf3c9800c9a401dcaad81e700cd32fac44b6df3a00c75134d231f1c9700c990c2bb1918b0a00c1c57c55fdbaa0300bfead6f91e2c45d00b72ccc875ab8987000000000000000000000000000000000000c99e53d0964de4d000000000000000000000000000000000000c72f350a3d8f161000000000000000000000000000000000000bfad8ce16a95da900d1049ec1e466c7700cd2b8b2c427c10400cf664f3e1ccf27a00cb8b788cceaf00400cdae01bf321d2ad00c9a72031814eb5e00cbae751cac000c700c753f5fad36f32700c91bf68c33294af00c1ca4fad0ee56c900bf5dd9a9a0e7b9a00b72dcfaa2b6bd86⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨707,93156,0xcd3f008a10cba6100c96c97a4131057c00cbae7eb922d012f00c7d74d4f010791c00c9f6e047571430a00c5e65102a8aec1300c7e0ddc4bb0ed8d00c365b9288b44a5d00c51db9f81c942b600bd4a4360f837ae900bb4f3b015f3fdc000b1b92637fe17b46⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨519,95049,0xc1e374e8680d92c00c1f4aa5dc2e8c8d00c1fff7bece6e9ab00bf0c4040118317200bf3ed5d45e53aba00bf5ba852bbe6b2040b5ae48dd91267ff00b91d7d71d6bfc0e00b983b9af39f649500cb0faa55c2e9f4000c5a5293f711de1900c9636b9f8e639ae00c50848264a6429a00c78d39fd0f4935800c303d57e18aa5b300c560c3a329df9c900bf6df2735d9a23300c164e5b449bebc900b9c24b50244c71b00b7a0b4d3d53fdf100af21677f1272cd900c1ec04ab91750d800c1fd3a20ec5043700c30443c0fbeb0aa00bf137186419981f00bf46071a8e6a16700bf62d998ebfd1cd40b5f4f69afbc14c800b928d6ad508d28800b98f12eab3c3b1000cd4ebd720c5b25b00c5ab1c23d71bf9900cbb5f0ec6a02db500c50c2306b2f33c900c9e97423c085c5000c3081d5fad5e18800c7b2ab0f5be877a00bf7523b98db08e000c3b7c2c9559df5900b9cda48b9e19d9600bb00ba67e20971d00af39104d795ab40⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨837,96687,0xbf023f6b6b2355c00bf0b1ec36788c660000000000000000000bb290e9cb6e1a6a00bb604e71251fd420000000000000000000b33ba1d5764f83300b56626f8327849f00c729dd44f39154200c1ca7ac8b8bffcf00c57f3a84992604a00c11ac73ff456c4500c3a5d8de674909600bf114f1abd9566f00c1787447132369700bb85383160e9db900bda6327ebe2b24700b707a8e1152261300b3e5dd04a31408e00ab5651ee26735ee0000000000000000000bf0c2544d83903800bf151df46d25ed30000000000000000000bb39f7e7d32fb2a00bb71cb59e8aa6090000000000000000000b3a0bd894d396ef00b589d6d25b1962f00c96f0594a5de62200c1d8561e35acef600c7d834aac274c8400c123d8b14cd36d800c703e534453207400bf1b5f8fb7d36ec00c3cfdbc653a4f2200bb9712c619ee05400c1041c6c05b924600b71a92a2f0fdac900b72b55c2b3587fe00aba6fdff6c45a80⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨951,97271,0xbb1b593beaaddb7000000000000000000000000000000000000b7672dfdc3ca6fa000000000000000000000000000000000000aff253269c39ab900c33e4a18d7091d400bde8aaf83f7f6f100c197bbf5fcc6cbb00bd2c6d64dd4266100bfc0d69cedff08f00bb22f1163f6a1ec00bd94cef6dfdf23d00b79df5466f3725200b9d62493cf8e80900b1f8f25de444d3600b110c3cd6b995c400a749065a46d78a2000000000000000000000000000000000000bb2d567223b63b0000000000000000000000000000000000000b787685152f16a6000000000000000000000000000000000000b14b92342264d1e00c588306cfb764b000bf008225d44f40f00c3f666a9e9a733900bd3c9290cf96a4900c31486387ec077c00bb352049420b14400bff2cbc4517982e00b7bf75d3dcebb7400bd21a658f08793300b3220e370c407d700b35018436d44c7b00a7b710c6384a8e1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1150,97398,0xc1a0fda61e3e0a900bb1708555b2c20f00c10aad09d52c14b00b958b9e8e6727ac00bf247b5fc327cf800b75015e869e204300bd0409b4267c50400b3d5683ba0d3fc400b91e9626905ea9900af016e381cc962900af418af6684efdd00a38844a3b87fad0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨665,118163,0xb54334ea4a2433400b550310949e897000b558b83954048f500b12b0f99bface9a00b162ec1b12efe9b00b182c056a88480540a7bde5d4c80941300ab1e3a81e26804f00ab859d5d7c713bf00bf7d555f353c6be00b9bdc270bd983d700bd91d478a73e46700b7c11902d3293dd00bb672eb837824a000b55e879d74eb46200b902b6cc2a0b3ae00b196f2ea325052c00b3c36d64672ba1300abc4e34d6c9ba6e00a9d8e681455951c009fd9783531f8c0c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨289,115261,0xb14ccb76c301efd00b15938f4d85ca420000000000000000000ad4b87f872f459400ad88c54d53693a50000000000000000000a5319e1c26cc76f00a75c2bef3e585b000bb6afad197c8c8500b5a63bf53e9add400b988215c630ff5400b3b4e4efe44a6cd00b76a2a4efa6951000b161e827ff1a94100b512dffe8b0472000adb1adaaee4885100b10d83dd15095b200a903636316cd21900a7012663d950128009d07e2dda12fdae⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨312,113450,0xad692b88a80c6a2000000000000000000000000000000000000a98ea82a0af11c9000000000000000000000000000000000000a1cee23594ce78500b76b6838deb64cb00b1a6b70c8de0ce200b58f85fc6e9c7e000afbe214044aa90500b379e53e5e9ff7c00ad73599a99c826000b126fe373436dc200a9cb7d660554c7800ad2a8b9db0a415a00a3e0abc319804ea00a31a0dbdecc94f10097eb1ecc62493e0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨335,112603,0xb37ba68c385a2df00adb7c1100989af400b1a4292005b99a000abd31b8c829e72000af8ee773748859c00a984b2fe0dc736a00ad335ca167861fe00a5c6f19cb5dc0b400a923b97fcafe1f3009f5bea26b80601e009f0c14af96075d40093738cc24ceedcb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,113302,0xa56c872d2606d9b00a57a4856288388500a58350ef114bcbb00a14fb04e27795bd00a19005444125c5a00a1b4ad0e5cb69fc4097b6f645a6dfabf009b2aec437bb5ca4009b969f52482f2aa00af92eebbf4170f800a9cdd3e4cb877f100adb97ebcb309a2800a7e41823c07ca4900ab9a6a3f4d02c6a00a589787dac577c500a92e95ee2f1010b00a1cbefac23c112f00a3ff5c0d6809b81009bd88909cb14ee90099e384bce7d9867008ff377d1e91b1e6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨237,114222,0xa17b7f534c3707000a1892c9b8c9556000000000000000000009d6e89dbe13bf92009db45d72d67cab1000000000000000000095497b98a755a7a009773bd90450e31a00aba3625ab518d5d00a5dbc3b61410e8e00a9c865424e5b27900a3efbc39e58b23f00a7a78dafd95e1ae00a192b8fa57dd54a00a53eaa3c80de7d8009de3083889b943700a12d20ae2626af9009912cd6d5d39e8a0097241a823d793c2008d24a1db77601bc⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨261,114352,0x9d9a6de3d646b0700000000000000000000000000000000000099b718dc11d16f600000000000000000000000000000000000091ffc76da6e841800a7b4ad7805dba1600a1ec566fe3bae3a00a5db9bd031081d400a10129c7d48dde800a3bc4c59a54cb23009da5d75b7f516a900a153dd6fe6045c90099fbe0403c7f02b009d4df3b109ad24c0095043f9cdc3fe46009346ceadd1292d50089165fe066145db⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114362,0xa3cc80cc0b1c457009f01f94af51a80e00a1f569b872e81a8009d0d6b122224ffc009fd37fe8964b3980099b7c305309c89f009d60dec246566e00095f71c93e2a182600994907f3f860bdc008f845addb01402a008f2e2c882b5088d00839c4c152afc473⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115027,0x959569b221322470095a44f8faff57f10095ae40be4c425b90091714debaabdf3c0091b5ec42ae1ec4e0091dcb6e01ba8cef00875d64ef440207c008b371a620870e27008ba7353d1c59129009fdbd1059ef0740009b097ae8a95da9d009f0046a1a36161b00991163ad175a4f1009bd4396f851f1a60095b4d63e1d5ce38009952cc9a640b6210091f517c8bab2e1c0095194e3ac542498008bee4f5b28973da00892a0d829ece8980079da99654517229⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115684,0x918fc716b57af6c00919e9cdba826e0200000000000000000008d718b50b73dc9f008dbc77c6bf4bc5a0000000000000000000830fb337cadb0ae00873863673af81ee009bd3a97aa7c557f009703f518fd5bbb10099f53209b47aa6c00950a892276caf0a0097c93773488e7350091a8d596d3af01d009550500323e2625008dedbff4119bd9500912f693dd215b080087f30362a4eda23007f83b627b029a01007168a5c029962d2⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115760,0x8d934467cebe576000000000000000000000000000000000000898db4a10ecbb170000000000000000000000000000000000007f0c35813c40ddb0097c892a63e28d6f0091fb6c1f841b0c30095e954d030b06f00091044fe580e312c0093bf2fe85c868c3008d9f26e83844748009149ec6307a14250089d6104f99eced7008d295b015949c1f00836b76bda7aa820007571ba3e427238600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116081,0x93bc1c1a3552ebc008decfba255c63860091d9a8337f13e36008bf6654ba677f28008fab3d5ac62830500898784226c2f38f008d2f1cccb5cff2c00858c4eb97647c0c0087dd63dc94690e9007b37b52acce38c40000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117872,0x852bfb1f6c24a9e00853e1539e2ea3d300854855120b21c13007f7a0fb0aab8a760081008b5973c13d2008121c857b9dea2700718128b61cbef7e0075d6fddbc0e1b680077426332ea4978d008fa4c6ac94dbe450089cffeffc24bb70008db6e3e3eb9d2bc0087cb5cbf84bdbc2008b796ec17b9056500854f50e7a12f2fc0087e3570ea8686f6008136c7ea299f2c6008308683b2434913007775c1de549a23c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120581,0x7ff08c4914aceef008106f970f27a85000000000000000000007b14e513ef623cf007b8f2f5ed87eedc00000000000000000006d221e3c6da05a80071e5abfef5292af008b7659fba6e4fc8008598b823da1c49500897c8f24a912188008388d81112c3ace00873bfadd5cc1751008110b42b210e6d800838797f40d1673a007bda718601dd593007dc9ddbeb2dfb2100738168274fed9a30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122915,0x7b98d3d1f1568d500000000000000000000000000000000000075e48b885cf297a000000000000000000000000000000000000692b2925a9f9dd700873b8c07efbdf6a0081559a94124aec400853a38d58b8c016007f40d523becd74a0081fc36739c83b1b007bad57221987aa8007f3360e5f2849cc0077597bca61100d500797d7142480056a006f224e05fd130530000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124916,0x81fd9560ec10429007d11d8efa1c698a007ff23f0227f3ab90079f791e6c857950007d881781c2f796e007743375445839b70079c6612b08b16500071b3d7fce5ab12f00751383cd7a8790d006565a3c9020b8b50000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 274935608093364933514603787027455523219851112820544946796385419

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
