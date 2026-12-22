import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,55,26⟩
def factors := Factors.ofNum 4294 5322 4478

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34e4a9da399cda00d34e4a9da399cda0000000000000000000d54e4a9da399cda00d54e4a9da399cda0000000000000000000d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨64,65538,0xd5cd98ba08e53f8000000000000000000000000000000000000d72c7cb1c3d0688000000000000000000000000000000000000d75d7175ad4356d00d90c825cc1eb17b00d504f08628c5b9c00d966628956f976000d55c6bb59c96f3600d9ddc4f2b87d03700d5ce1a6fe61b62a00db3d7e17963da0f00d72e1f89596e3c900db9d974679b1fca00d7699176d95ce6f00dbb52c2861d45b200d1a06c52abe54a8000000000000000000000000000000000000d727d700baa3b8e000000000000000000000000000000000000d780eff52e4e2f5000000000000000000000000000000000000d7be941afa1162800d57ca0c55f52d9700d54eac345e96d1200d5fbfcf55c5670800d5bec3dd28e0ca000d752751531e6b1b00d7282b4530e9f4900d7c138c6641b08200d783102a8b1461000d922a2bc243441a00d7ce55307ffe19700d91f0a0934f145a00d1cc0837631a973⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,65538,0xd7a289975b88fd000d759a7e01c37fd000d7c6dba122a4bfe00d7749b9a1a9fcc000d7dac624d89efd300d7799af1950af3200d7cae8518939eee00d75333feb2b447600d7628407a74604300d5695cfe97af1e100d3376815f8f620700cf32749fefa5393⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69207,0xd5e3a270194990500d5ea50c4d7dc83b00d5eeb410bf796fa00d51f8769d0177d500d53782fced0223a00d5452d3bdf0768d00cf30d67ec06f9a400d1668593ea5458200d1d662646165ae500db83bec14eca4dc00d7530392207b01700db650e40891e96100d7334a62130d18300db3113f948fd94d00d5f1b15c1c3c70100d9cc9b6abae352000d54dd918635cce500d9047312596882b00d30d6c2e2ee27db00d328a684fa18e2a00c93041e5f227b0600d5e10cc18fc1a4200d5e7bb164e5497900d5ec1e6235f183700d51d97373ac5ae200d53592ca57b054800d5433d0949b599a00cf28108a909da9000d1622299d26b5f800d1d1ff6a497cb5b00d918e8ca500e69300d75160e5e5274dc00d9037852979282d00d731c7eee1101d100d7bcaf61b88198f00d5ef1bad92b483e00d75113ef0b3945c00d54be8e5ce0aff200d57de68cc60032000d30b3ab122ee01600cf921e569c9de4f00c91f2a3d49176e4⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨586,76579,0xd3d19b771298ce500d3d879413af49f50000000000000000000d1dfe386f2fe87c00d303781cfcb5b6e0000000000000000000cbb217df0fb716700cdc9aedc592f89300d9efb3275271c2000d5a21d71936256a00d99a3bb365fa2ce00d552c11d9ded21300d935e975d28030f00d3dd35259be1a7000d797724372cebff00d3104c63d98397500d581c31dd43729700cf45bd6151668f000cd9934d8cfc24e200c561dce2c3252160000000000000000000d3cbe7d469e308a00d3d2bdf7ffdbb4f0000000000000000000d1d7fef91d2244100d1fee3e45b58a2f0000000000000000000cb930d47c8320a700cdb8cfab567c88600d7699a1861b330d00d59dd19d2e4e56e00d72c6ff117e57c300d54f18de9f0cc5a00d5c74f6bbb57ca500d3d774a6042569b00d52cac8b7528c7900d30c3999e8d255b00d31d9f91c44092800cf3ce3f056345d600cb2476a84fc86ae00c523ca687adf143⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨479,81871,0xd178e02567cbb63000000000000000000000000000000000000cf61b951b1d13d0000000000000000000000000000000000000c964efcf36e0e9c00d7e42635889cff100d38e5e341f7380700d775724576f595c00d32b82df857877000d7030793185d29a00d17de83c3b9de8d00d53258516d82b6f00cf7bf2ceff0de2200d1efc0c2132c3c800cb4eada0482f22400c9e2ff66d816a3c00c153d83a64f2493000000000000000000000000000000000000d17068ae9dee851000000000000000000000000000000000000cf56b659913eeb1000000000000000000000000000000000000c93f56676d9235b00d562ccff6d093b700d387631131fa45400d512efa6b67ae8700d325cdddf28713700d37eba0c1880b8900d17563c0e59431600d1c737dfd4f08fd00cf70ae29be140d900cf727cce22a226d00cb39a74a0fd7b2b00c75c967f51783d800c116c9e504955d1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨463,86131,0xd3232c8135eff9200d136af45abc232a00d1abb07f43e688800cfb6e5a497c79a200d1158e807f3cdf200cdfe354ff3c64e800cf2c70c135ad54000cbb528bb6071ffb00cba29b9f2ab876600c5f43d63830c60500c379b8d83f1e14a00bbb0eecbf05bc81⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨321,90030,0xcb2299d8a05550700cb2ba0ca937237c00cb318e8dd0b5aeb00c76b6602614ccb600c7a9372a42194a600c7cc701f7879e036cbf6ef560e7d77af00c1c9323c93006a900c3320645edade8a00d310d52bc19c56400cdb05bb762d6fbe00d17a32fe8385dae00cd20e36de17071900cfc66ecff64e74b00cb359898727773b00cdb7f4ef992ec0700c7e2c9f607d546f00c9f8664d2f28a6b00c36168fc21afe7b00c182b25ec427fb900b93028ac9286ec800cb234ffdf00c3e200cb2c56efe32925700cb3244b3206c9c600c76cb23368078f800c7aa835b48d40e800c7cdbc507f34a456cbf76616d2cf838400c1cb9af72d8955400c3333aa33af25df00d16435fce9e801800cdb13ed1becc6ac00cff0e013527e04d00cd217dc1942607e00cf2c1ffb706adc500cb364ebdc22e61600cd25b75c3773df200c7e416270e900b100c9599bc345f9cab00c3629d596ef45d100c105a3570682aa400b933542d4fea3b3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨436,92992,0xc755b7a4b6cdea200c75fe19864c13d60000000000000000000c3b87a84ef5f5b300c3fed95911449070000000000000000000bd2cbddddd55d5400bf3240a992705e700cf57ebb982effa900cb0cededf69d14c00cdcd8cd359ddcf700c95b6ee771e40d500cd0c4d93f1e07f300c766f4fd6aee10800cb0056ba4124d0800c516e270daddafc00c73f6c93230507b00bfb4b42a0fb979c00bf0414c33d845e700b585c8dd1ea96940000000000000000000c7573a657baefee00c761688f76466450000000000000000000c3ba9e586e2c77800c5008be72bdaec00000000000000000000bd2d5a01e8c513c00bf338214485d24500cdc20d79fcaf98a00cb0e0d291885a3300cd2fedab03277d400c95ce39b821c66500cb6304ff368837300c7687ed31fd0ab700c9560ec3feb370600c5180a1ea6dec7e00c5b07d46d755b0900bfb62fb5ea4969d00bd62395d5f4677b00b57e4a2a168109e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨451,94325,0xc397cdbf80ef400000000000000000000000000000000000000c11db62ba837f25000000000000000000000000000000000000b9f7ba59617e48700cb99c86e54053ea00c73e8a6eba8f0c000cb0f8eb895c4ceb00c596bf84f73b7de00c938f6691e9464700c3a139961373e6700c72b8d6dc393d7a00c1422d54c8e7f0f00c37d1cf7379d14f00bbc81684781dde000bb3c41b61b53df300b1b832b4921ee86000000000000000000000000000000000000c3a19781cfda6e6000000000000000000000000000000000000c126184e038db7d000000000000000000000000000000000000bb0b954cdc70b9600cdd71c3d56f847b00c7457def916f5de00cd3832c495aed2d00c59fae0d75f8a6100cb67ccc9b9f7f9900c3ab0b1c99d2fda00c958620840e8e7900c14aa6f5dfd603d00c5b6265cf71fc7200bbd8efec157aefe00bd6b964bac4adc700b1b623c10c706d2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1007,94844,0xcb131e1a009905100c3828255fe6487e00c96a9313431077600c1eb6f6afda74ae00c79e8c67d8a0dca00bff5123358837d600c5861141008e07100bd76a7c57b7d25e00c1d8229917557c800b7c8c9906756a4700b983722c45401ef00ade5061971812b7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨581,100972,0xbd343ab8cce750500bd3e7193f144fb000bd4526f0c79622800b96792b08b4cf4c00b9a1cc1f5adc9e100b9c2f908e6a4b746cb1bf6f258fd909400b3cdd52561d781e00b53108ec02d75cb00c5ad88502ad36f800c123fd9a76a082d00c50979fa3ebd80c00bf5b2d198767cd300c31b8c45be5e16d00bd49b8f7dcd9d7300bfeeaee49bcec6b00b9d8065515ed82300bd103000126949300b55e6561a12138a00b3f6261975f6e1700ab5f68cccc7c94a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,102104,0xb96d941b7cf0d3700b9789a5b96f6a5c0000000000000000000b5c4a827e69c33600b70429794d47b1e0000000000000000000af52c643d5e850300b13819fd6f66bb000c30098b18e914d400bd5668f391655ab00c13a460002f64f400bb940fb3883e9c300bf4f0185ea5b4d300b98048ee155ea0400bd2a283a481b8ff00b71ab2d10a78b7000b966e3cefb8ec2700b1b741ee9a3f1b000b13ea37036aca9900a79ec1a05c3d2f7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨360,102248,0xb5c09130122e89d000000000000000000000000000000000000b32db618f2f8b0e000000000000000000000000000000000000ad12cab6c04d5cd00bf31542e00978ad00b9943ca58e636a800bd7632e9780658a00b7de298f90141b600bb913b629a6f60f00b5cab4c6afc965b00b96958f748713d300b35184231079ff600b5b92845ff6583000add3be7aef4adf300ad71f4fba194a3e00a3bbf58a63347fd⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨443,102417,0xbb710fdb48fff4700b5e412f9a85f0d100b9c344832a3593200b51d8896ce60edf00b7e158e4279c10500b30f8cc789a548d00b5a9bf921b8fbf900af7d40adb89088c00b1eb4726a46728000a9b6e099b81771800a98d8bca422efa8009fa248be227eae9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨310,103505,0xaf2463dd967e6fb00af2dffca550629800af344f660a7652c00ab4de0056f3d1e700ab83c95d1ca156e00aba2812e2d6333e6ca3788ecfca3727d00a59e1f3f5de8f7700a712fd6531e14ef00b7c0842fb85729200b321c355aa0dac800b70e8a402f27c4000b1506bc71c1ea0300b51a63295064a7800af389c1a06f62cb00b1e1f6fee0c056d00abb5ff46c56b9ee00af03589f2c3c68b00a73c901487bd59b00a5c07c9b01c3373009d25efbe94fd5da⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨274,104399,0xab5b5952684d30900ab65c6b313739400000000000000000000a7a4c8d4222730200a7e383b1b788caf0000000000000000000a131e93c99d565800a31a037cf59100700b509d2b071f984f00af53b1d39b10c6b00b33e7fde473f3af00ad883066141a2a800b14c36799fe30b200ab6d0a869ee303700af214233660042400a906a5efe0dae3800ab54116a160111f00a38db05fb2d7efe00a3275ec7eb5c96d00997288de197bd14⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨327,104472,0xa7aa9bbf59384e8000000000000000000000000000000000000a518d6b5b674e5c0000000000000000000000000000000000009df76e621e772bc00b13c32a1da854bd00ab9149e4b72d86800af7b4d2b77bcf8d00a9d099e1a72b92800ad8e0ec29e4d82a00a7b43915612e53e00ab5ec6cd58fb56000a53a0f7c8330df100a7a2d6618d0de22009faa298d0d55fac009f616b5e4355ae700959738ff862336a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104598,0xad7de2eb39e72ee00a7e09d9e2e584af00abc9413ca192af100a7159b51c81c68100a9dda24b15aa89200a5029242640f49200a79dcf7fb3f791b00a163d8ca627e56700a3d45d1693f0f74009b95298d27010cc009b7d8a111ffb304009166ebf2d45a587⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105310,0xa119d523479b02200a122979db3424df00a12870221ba049d009d43b6514756514009d743ed9712a352009d8faeb1aadcfa10095667b50d7ed91f00979cadd762522fa009908d15e45f43c000a9c8f62d3d5774100a51ec21febe5d4200a90efa03b01ab6e00a3474d148f382ac00a7168587340bfa500a12c4f2c7e9cc2400a3d4d3f6f6b69bf009da0ecd6c010a0e009ff6041c275d21d00992de84e4ae7ff300978b15b09b04e9d008f04fe57a7f7b82⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105617,0x9d50e26fa234ea4009d5a943b2b407cc0000000000000000000999cf3c42f83f940099d6b64cd9d34810000000000000000000932429d58db94fa00951e2eb3c85b88e00a70a3c3dabffae500a14dbba8890e1b600a53b84fb684b3b1009f7d3fbcbec85e300a34667d4a9dcc9e009d613b91830c58600a11a949510dd63a0099fc908cd7c3cdf009d4d33fe92aeaf100958782f477b6a8b00950a7af0cb30ffc008b51975a8d32bc0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105063,0x9992c8a0adfdcfc000000000000000000000000000000000000970849fea9259d30000000000000000000000000000000000008f90d336c47df9d00a3310256537f1ee009d7e93b8817495200a16b68ce835ba49009bb80f3ad019538009f7b685b02bc2dc00999bab999f23f24009d4cd0c052c36dc0097273fc1141747500998aee1da131e5a009185b0809fd041b008fb79d14faed543008316be29286cbc2⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104884,0x9f5681189337c990099ad6ac4bd26096009d97ea7dbf398df0097ed2b60e9dcab1009ba6e6b9d817faa0095c68850899e405009969210586affab00932f4c08219e050009583ea8f7fe5cb7008beda7a4cef4fd400878dc08292ca707007b4f0ecc8c1ea87⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106088,0x91a6a1214ff1cb20091bba51d21ac3e10091c78b472b10838008d883f24cb7932e008def95864ddafdd008f113ac194874df00833cabc9b6c2abf008777e0a2ec506c4008900be907e9bdc1009b79967853e49770095d71d0c508160a0099b9e2e6ce4d4be0095087c9489052d10097b96900a9a40c80091cfa6df5bd195000955e141644cb4a2008f214cb85d819b4009138d41d85a016f0089296bfe6c9c7c0007f37cd5aed1c0fe00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107984,0x8da93473d06295a008dbc365b76206ad0000000000000000000898c03f848e43810089f235eb0512fc800000000000000000007ddd0f63bcd5c2500838397d6c290b4c00978a93b36568f930091e8a1943a060080095c4f50474e069000910c8b3e7f333860093ba4b0b6c7dc59008dc8d48bf716f9e00915b0ed2ed24b7a008b189f1a11aa3dd008d4e84871a94023008532ee994f1d9820000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109217,0x89af13b4e753f4c00000000000000000000000000000000000085b4a272d2559df00000000000000000000000000000000000079ebedf2e1a555600938d054a3300f76008de947d6d5e1ccb0091c2bb37072133f008d09da5bcf56895008fb351b54843dea0089be3100df3dfb6008d53a614a68c74c008709ca7e7fc7b1300894b5774ae02c61007fcf5bd24cdd3ac0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110152,0x8f8627feab0d5c80089df10b93213b97008db668bee1815270089012a064a7ba5d008b9ff14bae558b80085a3df907a099b9008937c9be10810340081bd20d4abf562200850d0193b482f4e0077260b9282b54a70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5125697947974557490511144168271381962586288710893774749736671258

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
