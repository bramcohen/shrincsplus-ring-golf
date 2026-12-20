import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K2N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,33,32⟩
def factors := Factors.ofNum 5084 9094 5711

private def p32 : Recipe := ⟨0,65537,0xd165039d2ba16e800d11d9c7dbc8125300d365039d2ba16e800d31d9c7dbc8125300d565039d2ba16e800d51d9c7dbc8125300d765039d2ba16e800d71d9c7dbc8125300d965039d2ba16e800d91d9c7dbc8125300db65039d2ba16e800d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨394,65538,0xd7a0c442d1878bd00d7a207ac8f1652600d7a2dc151e9c24a00d7d687631af8cf700d7e0a02b2f1d5bb00d7e660f123fe2ed00d7264745d2d4afc00d777ba32f478c6800d7a3ef1015ff55200db1064a0d6072b900d706e68beeaca6d00db5ec6774b0af1600d7515cac0635f1700dbb9c1d1fec779e00d7a36ccb8192ce600dd0b33866bd064000d7ea0782d4d29f600dd23e7ee377a04000d7befd13e1b1ea200dba25ae7d76452d00cfd1f1ebbf1e2f400d7a1812be29291200d7a2c495a02157c00d7a398fe2fa729f00d7d77259748fd6300d7e18b2188b462600d7e74be77d9535a00d7275666670b2ce00d778c95388af43a00d7a4fe30aa35d2500d94a6b8dd1a98b900d70754713b7eb4500d9a9d4543045f1700d751ee832ea4fd000db0c61f3ecf698200d7a429b4929dd3d00db44e3a8621fd7b00d7eaf2792e69a6300db60e950be4229300d7c00c3475e867500d9d428c58c9d5a700cfe28215802895f⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨536,65538,0xd79b61b1a649e1b00d79de959e987d050000000000000000000d73de727971e97f00d749047502a12f40000000000000000000d3301f479e4d65200d3d74ed9e779c1900dbde6807525ee8000d7b15e6896aaac200dbecc1f6e65726b00d7b9e779efe017600dbe0c33cc5149f100d79fa3f32a3c67700dba94ed506e281b00d75029aa85c3d6b00db20ac97692816c00d52801aec3e37f800d505b713fede09700cbc88b7507f22a10000000000000000000d79cf02fd052ce500d79f78efa9b71090000000000000000000d73f22d390b95e300d74a44d68e4eb520000000000000000000d3313ad80d9830700d3d8bded5c662e500db2617cbb6b910b00d7b2e4e482c915200db2f890dee8823100d7bb82eded688a600db28cc9fadf56b400d7a134476568cbe00db07654106a8ece00d7516d09147b68400d9655927513275800d528d2c690314ac00d33447cb37cfca700cb6c66797c2379a⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨303,71840,0xd5d2b06607fb2df000000000000000000000000000000000000d513a7e15270070000000000000000000000000000000000000cfb2131dca3879f00db9bb8ed167b07500d763b95802a319200db6bfc3431c6bfe00d734a094e0b175000db2768aa4a932e600d5d66ea377502df00d9a07a77b64df6700d51fbb62bd63c0b00d7a091a7016ae3c00d15404a5680948d00d10a5b8e265457400c740cb38528936b000000000000000000000000000000000000d5d4760007d9f02000000000000000000000000000000000000d513c860cb660b6000000000000000000000000000000000000cfa2fe584a3993600d9fefb23017342e00d76580d78b81eb900d9c55c859f7549500d73613baee5cc9d00d9712e28d6c924600d5d837989b5a1c700d9058987411d94000d51fe59a9145fe500d7064e6ccc627e800d14cc4198b6989400cf4096268e1869800c71e7e29e61e463⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨412,79298,0xd91dfe796fdcad700d57ea6c49acf82700d7c93e8f30140f200d5284c3b09d4da300d7481b38667ee1900d384156cd7f485900d58f26ed2ee658e00d1845a375b8929800d34398cf9508f9c00cd2b1ac51fd52b700cb0a687b4d074d400c1d195fdc5b686f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨498,85150,0xcff16679e9bf24100cfff220f8c452e700d104137f7fc6deb00cd5f71335a1313600cd965b8de01404700cdb5a5cff24be9b40c53ec277924d22e00c7eb06d59bce31f00c9521a70f7244b900d7865ba111f47bd00d33c5591f9cc45400d71f11de9f5620d00d1c2a5bcc046b7400d5732640525528400d107260775ae38100d3897077425181f00cdc980d5b81556a00d103307065488d300c98ac4e3a73f05000c7533429fced52e00bdfa21438eb0c7200cff203d7342463400cfffbf6cd6aa6da00d104622e24f97e300cd60132ca5b851900cd96fd872bb942900cdb647c93df127d40c5436d188569dab00c7ec827b8b481e100c952d843eee141900d5ea33d0ca509c900d33ca8106ebfcc400d56a8629744968400d1c31f2cb7c5bc800d3d6f736c4adce200d10774b61ae0d7b00d1f7d0d76de705300cdca22cf03ba94d00cf52407afe0b32e00c98b82b69efbfb100c5b23b342f2ddda00bdfc7438908ba11⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨599,89370,0xcd37fb084f8f02100cd4059e92370e4c0000000000000000000c9b4e67fdffc52f00c9f5b55a116c00b0000000000000000000c1d59f279210f9700c529c96a967e1b300d5140ccde4dc01100cfb6e0dbde2023a00d382734b76726f800cf28d21291aa69b00d1d980fa9901d3c00cd462b47159c5bc00cfe18fdb824e9c900cb106c43e6dd0aa00cd43dccd234d7a700c5c0890a77554d100c3858bd2b71194200bb1c59accecd2d50000000000000000000cd38b4e3a44944300cd411596443f5f20000000000000000000c9b60d3be401c5b00c9f6e912605a8b00000000000000000000c1d8abcc47b59fb00c52a824a76ec79e00d35bd732b4430ed00cfb7cf7ec6322ee00d1e9d54cfb662da00cf2976ed3f4072300d12d606954727aa00cd46e8318e9c15d00cf34ca4f2cbd51200cb110a3ecb5f1eb00cba42a365c5bc8700c5c165b2ee0e64b00c1f99725f08450700bb1b1ce607e6015⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨637,91729,0xc97ebf9d1d32350000000000000000000000000000000000000c71583a894d375e000000000000000000000000000000000000bf75a7ab574fb1b00d1622da849888b900cd1693430179cb900cfe3349b0461e9b00cb6ef278b9b36a200cf200001806fcb500c986fd26f73066b00cd1d1b6016c5c7b00c737e4590f40e8a00c97150c38c40ffd00c19c7ac28edc5ac00bfaf572b5df655f00b70473de9c97bd8000000000000000000000000000000000000c97ff1da475691e000000000000000000000000000000000000c7165871aca5b5a000000000000000000000000000000000000bf76966b1795e9800cfbf1c8cc25b51700cd17743cef6eb3a00cf32d134a75b89200cb70195823f41b100cd6f3721d0c7b3e00c988330ac54f7c200cb6e148b5e0636a00c738c54abc2732b00c7df5cb2a4187ba00c19d0b5178c17c800bf196b2970510ba00b702ca2e922448e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨694,93324,0xcd0fdfa6366977e00c95152f7ae336c800cb6e1dabe0e8d6e00c7b2ca77be42c1000c9aa4c61d9aadca00c5be5195160f85e00c795a06624bc78600c344f19166b7e8100c3dd4c06bfd554d00bd1e5361a05d2a700bb0a055a4a64d4e00b162fd9ab566851⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨497,95290,0xc1b669dee74bcc200c1c634ff032487800c1d09467c0487a800bdde1c31f4d4f6700bf1d010dc834b8200bf372f6d03a1ed740b567dcc90600d1800b7eaa7ff7019b8400b94df65768ccdf600c9f2ef1e2cd26f800c58249f82bb683500c945586accf2e3a00c3e2ffc287bc77c00c769c8defea544000c1d7a5848a747b200c53e86294b85de000bf47cc82c1f2d2d00c13b3358ca4d6f300b98435051981b1e00b756ba8f8a52e0b00add9ac083cfd0b600c1bd8233675a64400c1cd4d5383331f700c1d7acbc405712700bde9e73e66110e900bf22e69400d2c4400bf3d14f33c3ff9840b5a02ee3e8c71db00b7fc8bdb5f8b2a300b956e845608598400cd2aa5d913dc45c00c58743bb42415a300cb857c311b0a66000c3e96cb189bae8700c9b11bb0b4e8e8f00c1debdd90a8313100c77d51ac3fa16a300bf4db208fa90dee00c3795720336f63300b98d26f3113a6ac00b99a4ba7069fe7700adf7a8cc6dd62fa⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨770,97000,0xbdce3756396466200bdde6124d2f00a10000000000000000000bb046029d06aab000bb36313851db3110000000000000000000b3077ee2f244fe100b53176a3682994700c70ec2156a616eb00c1a02288a15a5b900c55af769195e21500bffeece678d6c3c00c37b8b2777fdfa000bde9a7ea6f0da7f00c14f4d5dc8b5a3a00bb577cf2b665b9a00bd707ec4220158a00b5c3b6bd373efa900b39176bab186ee900ab176c884ef00070000000000000000000bdde61ae9d39d7d00bdeeb57dda885990000000000000000000bb11f8795928f3d00bb44428cca96ec40000000000000000040b35d14c43277c2900b54d2247c7ab17900c94422e8933254100c1ab99d0391f64300c79f5e5f999667e00c106ee21ba2f33700c5c65e3e67edd3e00bdfa18e12a355ec00c39167a65ddf32d00bb65db12937aa8e00bfb92441dc958c900b5e1120daf72da900b5e09c1acfb680500ab54518413f0c2d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨891,97650,0xb9f451c1921a4cf000000000000000000000000000000000000b7371fd25ce63aa000000000000000000000000000000000000af9e0a92e16d6f800c31ddcae8906c2300bdb619eed6a045a00c16c7afae16af3d00bd0be0f0218ff3200bf8e68047c63d7b00bb0102da1dd138700bd639efda44361600b76822e1014072200b995fbf7e60ec2100b1abdb061ce885300afbf59516eb460500a709b00c9689223000000000000000000000000000000000000bb089c98780c670000000000000000000000000000000000000b7509a9b319b425000000000000000000000000000000000000b11208645c97f4f00c55637c8119a4f700bdc9fa3c7eac4e900c3b455d9870b81a00bd18faa09e766a900c1dcf3161ec9a6c00bb0f9f82fc6b64300bfa9babdb53d89d00b782a59a9d3641400bbe6057c6d317ad00b1e5df56a14aa5600b30bc53a9a3fbfe00a75c5a3ee528f45⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1092,97810,0xc1670f51e2d4fab00b9ea83f3810893800bfc8faf579b405600b92d19e6f10c1cd00bdf19e99b2178b000b72277010f2b31300bbb5fd609c2791c00b38e5f4d44d825600b7db1d4d4bf09e200ada59220ccd46d300adf9e104c28e89600a3306edb259ad33⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨652,115480,0xb3edc597fb1fd9200b500b6937bf4c5800b5072ade33dece400afcf7839e1efd9200b11320b2cbb444d00b12bda3804117b440a7567a01b9085b500a9bdcdc4f4fbee500ab2fe41bd9050a000bf104e898f9473300b945fe5f504400400bd254fc9255fb7600b74faa69111cf6e00bb0bd464882a05600b50b9090388f65b00b788d957e7fadf300b13b8ab49aba5c000b35ac23972ff9a200ab617503b526a6a00a96758ed794ab33009f6e4a1aa634d41⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,113526,0xaffdbc42329827b00b108536e504d3cf0000000000000000000ad004f0bb89b71500ad2fd559826201b0000000000000000000a3d4ca9da444f6e00a70e390b58232b100bb0873b540334bb00b53a0bc51ee951e00b921ef2fbd5b7a700b349c228b79bc7f00b70fa995edb1e9a00b10eef2e1f321e500b3a184d9980a43e00ad4f94c3812d6fd00af9cfd80c4d882700a7939eb8f9e755700a586ea896b6b794009b971a5f3a65423⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨332,112158,0xad1476451c40cd1000000000000000000000000000000000000a9335bf63e3a2a7000000000000000000000000000000000000a161da8c4d0ba3600b70b37bd4ad1afe00b13cab2a57cbf0c00b5291218d6a2a3700af51ed798b9c78600b31c06e2fc6513a00ad1c3c0f64807b300afbfa196fd2648100a96284cbb3c57bc00abc83000a27a48700a373ac97febb2fd00a1aa2ad3ad432e0009775f05a23e972a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨365,111545,0xb3180c49f715ed600ad4a058650afcf200b138c75786492bf00ab61b92825ff64f00af2b877c7719c0400a928c11a2a5a33c00abd105c0364db3000a55d39a30bc2bb600a7bb49b1ec06294009f0861c66e3285f009d8e77fd041ad150093140acbd9c85f1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨332,112392,0xa5149555e0fa62500a51f15951f97ec000a525fb2572ee5bd009ffd4a04b605e7e00a13006f4cc433b500a14c2a2a4a2cc7240974168c4ad347610099bfd57db44d918009b31c21e46d1fee00af2911140b1d27800a959ed04f76a9de00ad47ff823eb4fea00a76d4ea363f7fcc00ab32fc4226d820300a52aae0357c131100a7c6e6c3d71afa500a15e0510346f37d00a37fb0683e4119c009b63d888631a4fe00995bd2a294c18fc008f62de919080cbc⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨281,113459,0xa11dc5e1030a70e00a1282cc8828e8ef00000000000000000009d12d8c10212327009d48341de6e5cc4000000000000000000093d8f9002972fbd0097127c04f6815ae00ab348f923467b3500a563092d25fae9600a951e02ee2bbaa500a3741bd1d3dbf1400a73b21b0e75926100a12f7005ed68f1500a3db83a2dc5e777009d6bdf2b077fab8009fbfc7035ea184e00979908d0d6266c700959a6b4fe3f4bb5008b9956e80f570e8⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨305,113740,0x9d3263b8cce27a80000000000000000000000000000000000009945e0c15ccd319000000000000000000000000000000000000916b48d9d4d734a00a74009b9b78cbea00a16d63824310b0900a55e3de562c12c1009f7f5f7f785472000a34846d7b49d2af009d3b0622ba5377a009ff6b203c5bea3100997a2af55d5ca2d009beb6c2279bb6d300937c373047e2fb10091c5bcf6b4f26e700877e42d60278cfc⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨336,113894,0xa34faa6230a47e7009d7c3ad40131d4400a16ec01a70b310c009b8e4469c1d0cfd009f568a29a1166bd00994507995d03296009d023e6e9b4ad080095714a12f0a58530097dd4eabe649bce008f119e3c0e4baea008dabe8eee1bb5a900831d3f2cb35e0e9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,114957,0x952c63f1e733246009537e455775b34100953f721fd0a745900910df9b04255b0c00914231f5ad63a3300915ff304a92c3ad4087546bc19e0cc490089d36cb4bb98167008b3e69a931fb6be009f610af5211189b00998b28b958e2940009d7ce779d216b380097978117aa36441009b5bc7aa6361df0009544979a4d57d860097f63b7ef2e4e01009172d487c93070800939e489dca81d63008b7240069cd5fd00089791635eadb617007f75d9cf29f39fe⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨250,115944,0x9135aed675da8490091410465094ba7900000000000000000008d243af77294e40008d5cb57c53f9aad000000000000000000083f9ed4b665397a00872091cf5387960009b6b5f12b9b69410095925987e6596f200998557e86fd2c7700939c88ebd5277020097632c5625a388b009148ee8448daf1d00950641c116c117e008d8276458441a15008fe4c6f960ecc0d0087ac31235b881e50085c0e65cc0ea6ef007bb23a4fce4726b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨275,116040,0x8d4c32717869a8c000000000000000000000000000000000000895ba278260a7f40000000000000000000000000000000000008185ff11c63a0e00097768f9126a6a1900919c1e570216d69009591d89f20deb59008fa7e472fdf76f20093714aac8d92a98008d55941858d524d009115845be5a08fd0089930cd28e39d2d008d0b042a752c9f2008391b8968682a320081f280325045890007798df08f80ab56⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116020,0x938796f0326eacb008dac0fa22ffc7940091a41cdf066d04b008bb84ec844c8439008f817847a77315f0089612de70cd362c008d1de046029514000858ba38cae9f98f008904e284d2cc910007f2668ff10b674e007dc6dd28bf3bfd60073291e5f5dd53c8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116681,0x854bcd4ce988dee008557c445e9121aa00855fc058d8262af00812ef0308140f79008164e6135a2fe060081836759d39b92d00779e1cbc00e9489007b1127c41457db6007b66243d617536e008f97c80d3f854350089bcb5557745293008db19f78b79ec070087c40efab9dcf7a008b87275b5bfb64f00856509ff314c9be008917c86a24fcb730081969319c8f13c00083cfc26d541a264007b9c0b2eed0baa100798dc57c9638b9c006f9ef3910fb2b8a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117027,0x81595cc2886cb3e0081656a5945bed4c00000000000000000007d4d8f8b2105237007d896f3f5f87e8c0000000000000000000752bd555b9646fa007759e55fa1ba897008b9e0221f6f31820085c2ecf7052351c0089b7dc221e47f3f0083cab6712afc95700878f541701d2cf300816db76c323ce9200852686f710a7545007db0ca0fb322df80081138c50ee660830077ee21cb367d38d0075ee64085a43b15006bf480ab17416b0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116440,0x7d6e70e1b97d141000000000000000000000000000000000000798351e469688fd000000000000000000000000000000000000717cecacb3e8f040087a11a723219cd40081c6900fc20c0bb0085bdb517c72e3ce007fd1f6717de27ac0083994054b36a8cb007d7866c10c0492c0081340dea4f580f60079befa03975ba3f007d2a56784cd09d50073bd5ff16f9c0cc0071634a8db4c1f5d0061d6ea5e453ae4a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116017,0x83a219c6ebb8058007dc7caa8e9dc5850081bfccd0af6a0c1007bd41795d2d7c6d007f9a7bd914a139400797733bd6119a89007d2f5e8a94bfe5d00759f8809bc6c3dc00790e110b2a9b019006dc8ad51133c3a50067855fafeccc697005985f022e85573e⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116939,0x753b9295c119c6600754ceb97264521e007556be1a2487eca006fe4040b1ef1ea7007138cbe7ca1390200715ba5a60772d6000651dc24ce6c13f5006959ec8ed58ae7f0069d93a37388a242007f9f6f675dfe9e20079c355bc2665839007db710c1c8d09bf0077c739527e682a5007b85cbc0ea7fdc900755d6f707af961f00790cb9020567993007171a9f9de6e4710073855604d47f044006b123e8195f2081005d9a70d77e5ee5d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118562,0x712581fa6c898550071345429debd47300000000000000000006bbec492a52b8e6006d23287faa114e600000000000000000005fae7dd74947262006564b4c1859e6db007b8c3988016a8d20075abe95a4cb103200799c9591e92ea090073a88eb95116e1100776810364ed321300713e26ffdff45ac0073eec78e8972d4e006d4ced4a47cb8e3006f8a756bf16593000671addc2847a13d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119590,0x6d15a3881c985b800000000000000000000000000000000000067d3539d25eec720000000000000000000000000000000000005bbbe8d1fb6ce0200776f67a9f1a921300718b4cf8ef82d1600757b727a07265b8006f84f925e4675b4007348c6145ecfd60006d20bf66701b2f3006fc448ed43b9b380069268ec5a3d0f55006b78106fb9b0cce0061aa6f15d84d25e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120316,0x734f17fbef63e7c006d6795de8432fd10071579581179281c006b5ed164c34834a006f25f21b8e7bab00067fdedff1e9bc29006b88504a32280620063d0a03833800a800672a39b6c85b28d005909577eefe2b860000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 59920487788464517439852948199122543380040322507174788377980

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K2N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
