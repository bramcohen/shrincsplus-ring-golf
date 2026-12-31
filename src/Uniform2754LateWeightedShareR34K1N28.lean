import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR34K1N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,28,34⟩
def factors := Factors.ofNum 5394 10244 6095

private def p34 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d541ba9567f689600d541ba9567f68960000000000000000000d741ba9567f689600d741ba9567f68960000000000000000000d941ba9567f689600d941ba9567f689600d192293ac1f42bb00d141ba9567f689600d392293ac1f42bb00d341ba9567f689600d592293ac1f42bb00d541ba9567f689600d792293ac1f42bb00d741ba9567f689600d992293ac1f42bb00d941ba9567f689600db92293ac1f42bb00d9014856b0e6bd3⟩
private def g34 := p34.grid factors row 34 Table.last
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) (Suffix.last factors row) ck34

private def p33 : Recipe := ⟨668,65538,0xd5be66b17bafadf000000000000000000000000000000000000d7222c018e3cf19000000000000000000000000000000000000d74ddebd57c441800d903a4eedb55de100d3f8c80acbd6a2800d95a8ed6616b08500d5510155ba2dbee00d9cde1c8fb5452f00d5bed7214241c8b00db32914a5b3c69700d723aed02d10f7500db8d76a254ea1b100d75a10550151a2700db990f53df1898900cf8676b948dd07d000000000000000000000000000000000000d9153bd308c61a4000000000000000000000000000000000000d9684151e4dc9ea000000000000000000000000000000000000d99de60f9a9496d00d7623a93b6e7a2f00d739ab81d18114300d7d8c38c9e1fb8000d7a2b838a357add00d93ae811b5971b400d915821febddd4100d9a173c20977b9700d96a2504853980500db0cb96a334d25600d9ad2593617a81700db0113bec21e22600d198953b70703f5⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨947,65538,0xd97c0ea1d398bf400d93aa2cc8cf747400d99b95c33f2286d00d951b95cda818a200d9aab567b8400e800d9536faf63607cc00d9963e19d52601300d92a972972d7df800d92ae373fa5abb200d71bcd27581a20800d3019ff092edc2100cd790730271aa18⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨440,69842,0xd791e6b836d07c700d797e82ade90c0d00d79bd9eb53ba9a000d5bdb7b36d0475e00d5e7f0ac643be6e00d5ffff7a7de11d236cf0d999558fffb300d1ca0d329f530b400d33ce0e5a5e7ecf00dd50d9c7c66ff7400d925b941f25985100dd327d0a1e9182600d90696f6760568b00dd00b3f9fed7b2900d79e89db3b7f05100db75be6c6c4406300d707a1d152de2dc00d9845bc4f4d021a00d372a5259051fe000d18d0e05a07217700c7ce6baa8873e6900d792da2318bfe4d00d798db95c08029300d79ccd5635aa02600d5bf1d1860ddbf100d5e95611581530100d700b26fb8dd33136cf17573b0db3b2c00d1ccf71e0d2a6b200d33e55db5cd39cf00dbd6076f4a2592a00d9265211a941df900dbad1e6675b480d00d9072547d7104ae00db68a29a2e56b2f00d79f7d461d6e6d800db07e03e7b9f1db00d7085483cccad2400d913816df08e02800d3741a1b473dade00d1076a97569c49100c7db3881266f37b⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨663,77790,0xd5602455e09975700d565ef380b4e13e0000000000000000000d34ef0735a3a81f00d36ee385f681b6b0000000000000000000cb735c1e914200000cf097db234821fd00db90e9c5f4f82e100d750550fcf44cfa00db456b0b4f9b36000d70a97a85815eee00d9dda13f1b5f91700d569ee5f20dd98200d92c395523057f200d383efbc7d2338500d7060e411371b8500cf97c95e44ceddf00cd3eb318593068900c3e04b481a094620000000000000000000d561f3000aa65b200d567c0b2b8d16ce0000000000000000000d3511b4481c06c300d3711caaa25d74c0000000000000000000cb80bf73beb646000cf0cab2f1cbf43f00db19c7f1de89d8000d751cf5ef96cb5900d9cb711ac7bf20d00d70bd28d147bafc00d95259df1c16ebe00d56bc1c4afecc3800d7aba8bf5686dc200d38631f86f5406300d57748671a594a900cf9b3d2994c4ad100cbc697bc11d29c500c3e245cdc9190f3⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨707,83367,0xd304a9bca3538c6000000000000000000000000000000000000cfc4c57cdb42d9a000000000000000000000000000000000000c9223b997ee8e4100d9686a3aa4dffd800d5268601733452700d90fe73f55fa23000d3b0061d172517d00d76d733feafb14600d30896682f40a6100d59cb6a547ed57b00cfecbfbe9a12f6800d332c771572003400cb656a6bf496c6500c953bb839a4a4b000bf9c4852309dfd5000000000000000000000000000000000000d306ce54edab04e000000000000000000000000000000000000cfc944db1b4c8a8000000000000000000000000000000000000c92bc478dd868f000d7fd152bdfb748100d5289cda683579e00d781fe5d47546cd00d3b33f8ce2a6ccd00d704648f501b58900d30abf349ab91ae00d527f6b1d54133100cff1659fa315a9000d1bb7eb351a042300cb6a9f79276b3ac00c7ec52428dae96200bfa1a69bb2c1a10⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨779,87710,0xd57ff08298a571100d1b64d8e61596df00d5137eed90f85ef00d12e8dd0db5f99000d3597676f3eae1000cf52971a6ea07ce00d1627646ad687d900cd0e8cb1097714c00cdb8af462af2b5100c5c5ed2abc35c7e00c3c0155472d292a00bb06482452937a2⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨656,91760,0xcb5e2cb7a98672d00cb6a27f2fe8ceab00cb72066b569f16800c7838df51d71f9d00c7d011bdec500da00c7fbaa981e2a11700bf038efb9547a9d00c17d35f4f3aca4c00c304dd0b68af79800d3668dbaf9a12e500cf1a03b32b3909800d1e5db37114b74c00cd6f239c2b9c94e00d119cd9496250ae00cb7762dd4108e1b00cf0132a8c03487300c90baa6f792332200c9facf85410dbf200c32fdcaaaf4d89000bfe4b4d3be1f50500b74f6a7c1695cf900cb60dd9d4f7357100cb6cd8d8a479cef00cb74b750fc8bfac00c78837498e0769900c7d4bb125ce57d700c90029f6475fc0936bf187aa5a22fce400c18408f7ee390a200c308468ce5f5ac200d364e1b2923c83700cf1bba1180a01fb00d1e6dfa9126191500cd717593f22e8de00d11c18fffcc930700cb7a13c2e6f5c5f00cf069a0cf7655a300c90dff19b16dea200cb0c62bfeaa5ab900c333462c2c93bbc00bff8b22323f4e3800b75772feb7e26bc⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨686,95125,0xc772d4176aa991800c77f7f3bc6b7ba40000000000000000000c39c47366b5d29700c3ee63c472c2c290000000000000000000bb78dab757beef900bdd0b048809b2fe00cf9f5109183238a00cb41d371e9daa3900cf0f1b5c501ae0500c992a3a11f4300000cd2dd0c4e48299500c7885421eb23bad00cb0ce31b5b681aa00c512a642d681a2f00c722cc0fe701eae00bf5b8bb0f1f8a5900bd1d14f1819a56300b382caf0273b1ef0000000000000000000c778cbeacd856d100c78586fd6b840cf0000000000000000000c3a5da4c22ddce500c3f85685a3f49510000000000000000000bb9eb5798714e6800bde1a75fb91bccc00cf9e701c73d4ccf00cb460149f865f3400cf10734cf2fb22d00c99828dee25e2ad00cd30fb5e151604700c78e66be0d44a8000cb12882c45bdd3500c517bdfe23d838500c72f627108d0a2700bf64abe675021df00bd275b7f934fad200b39270fb3425c1c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨687,96933,0xc38ceda3b9833c1000000000000000000000000000000000000bfe34b7b1ea0a9b000000000000000000000000000000000000b924d062b8ce00e00cbc16c97eb678ba00c7598115f93332a00cb2042b9b0ea79600c5a8ce9d56c9fad00c93c16f9a1a19d500c397cd99447682400c718d91f32116ad00c1199c3e8d3ac5400c33a249e8b3331000bb40044b0493bea00b93aaaa885525a400af654a138bb4150000000000000000000000000000000000000c39df59eba7d573000000000000000000000000000000000000bfffe1d4fa451cf000000000000000000000000000000000000b95c1067ed2cbcc00cf895b1bb77950a00c765a22d4563bf300cdf898cd4cd071b00c5b8853c45d452600cd14a7dbdd0783b00c3a8f3fa6d237c400c9eb9f11bb84bd200c128481c395048c00c712f3ad03b57e200bb5c51a445b02a200bd1368fe1f3064300afa6f045cc8880b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1684,97778,0xcb9d2b6d52f3d8c00c37faf3e5d0c65d00cb06ab615fe64e400c1d55f47787a65a00c91cbf59154d42300bfc0389cb74993600c5efa2afd5684d900bd2b227905590b400c305f32909c054f00b717b70910457e800b7eede81f155b1f00ab7770d9e627c21⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨995,120238,0xbdab442c4b7b22500bdbd60a4aa9ef6400bdc945be86b338600b96f93fc8ee67d400b9b8ef30d72cb3200b9e2bb533d27e5436afdc9cfc9673c1900b33826cab8c222100b3aa2db030c71db00c90edf9210c604200c33a319028abe3500c717d4b35c1546c00c1357182c6d51b500c3e6071523998d800bdd16059e63ef3e00c14f5a98e0364e700b9fd413f29de32300bd0c78a1b3fa64600b3eff6c27fc913300b1de2f3e2c656b800a7bae70c9aada1d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨297,117528,0xb9a2e89e1eacc2b00b9b3b2c99b3b0450000000000000000000b5818d7f137554d00b5cff4ad8dc43050000000000000000000ad33eef5265ec0500af71dca2d5b062000c3f1d7bedd4414900bf1ce0c7851a45300c306fe89b95b1d900bd1f705ace6e2a900bfd6c7127c16f7600b9bf70c022971d700bd55d5f21f2952b00b70232ae3bf6c2b00b936c69168d429200b116adf8d1f9b0200ade6effcb4dba5200a3db50a169d0812⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨330,115830,0xb5b18ec6162671a000000000000000000000000000000000000b1bdda9a586734f000000000000000000000000000000000000a9c3d71532ab2d000bfdb326d394cde100bb0fb83830739d100bdfe565ee4f37d300b9175caf520a01700bbd392212c8c65100b5bed3c14f6558b00b95de8c9b52a3c100b304e0f9738720c00b54c90fdc0d1db100abf2889ce58352c00ab00900725bb7a5009fa759210516760⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨366,114975,0xbbd89f5392ecb6700b70cfd344976a7600b9ff123ebec7a3600b5167da915eb06900b7d692c9dcdbda200b1be1457a802d8f00b55c839d240699500adec45f804a25a200b1384f15885a5aa00a74af8a9b5c9ed300a5cf1f282a10f15009b1848ece7dd3b1⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨327,115635,0xad8da1405f314db00ad9d6a35b7daac000ada7c8321adb21e00a9576c1f750def600a99d08699502c8a00a9c4b22b989db40369f6a0a6aa5ce96f00a31056bf3eaaffd00a376cb1ac95e9c900b7de3995aeff61100b30d2717b48f3cc00b7001ba40f8aba800b1131e27f7b87f100b3cdf4b8bcb6eb700adaed856a9fb5f400b1470021405593900a9dddd618576fed00ad011ed4db1b91c00a3b57f13e86ef7b00a17880b511d769a00976f6b51610b227⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨271,116551,0xa98b9de0f05cd6100a99ad56ba274ff50000000000000000000a56391b5f7cd94400a5ad8975fd490c900000000000000000009d03fb56565d65e009f4548c30c4c4b900b3dbdbd0603fa1700af08d6fe3ff168500b1fa55612fc37ca00ad0d2f539a64b4400afc8106385da9c200a9a5771a3554bbf00ad49a2a4fd1154300a5df067f48729da00a922df790264367009fec3836ecbe065009db74cfd089938900939fb7d5177ff3d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨301,116725,0xa5992c9c31d42de000000000000000000000000000000000000a19845372f6c18200000000000000000000000000000000000099885731e8e65ac00afda0d30ffece7600ab05f6ac356808b00adf89e10760b9cb00a90ad4d22e0344f00abc9497a7610f4e00a5a573b53a52a8600a94ff2d7dd244f600a1df76e338b6bc200a535a9e9ed9ba32009bb905088c634750099d87e6af44456d008f7586e6048cb44⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨337,116818,0xabde3fefc024e5f00a7064d5956f5eec00a9fc8eeadc2f67f00a50ae3f377d560700a7cb8f5fde011ef00a1a2e82ed6518bd00a54c9f453471c1e009dc162ea255cdc200a121e17f1c6b1e200972297b389ad5b40095ab494019dd1b20089eb3c2c1fc4636⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨296,117887,0x9d732ea80a2b9a6009d820176b6e5706009d8bbdc8de0193e00993844aafdf7007009977d0737484dbc00999c059ca1f14f8368f45725c43537350091e1cbcb552c7a900934ada6003a12d500a7e43965bc7502d00a3066d4d9ef808900a5fc75f63ef87b800a106d77c4a8473400a3c0dec141ca2c2009d925fc943254d700a13642235dc1b9b0099b2ff7d2b6c500009bda9fd75dd935a009381e7fec56c986009159c8610da3a2c0087443f8a2c51077⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨240,118919,0x996fc34112fdb4f00997e005295773cd000000000000000000095427fc7a44ced2009585ec7ed18129200000000000000000008bd6c24edfd291a008f2151be48efc8300a3dfa2ed86d1c3c009f01252a6c5c76a00a1f40a77901ef43009bfff9bf5369720009fb8d6d75f384d4009987f33c7e490e4009d377f45e1a90f70095b309b7b912c6f00990c3074706036b008fb43990e6ff3a1008d947d44e4d063d00837160e700c8644⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨269,119062,0x957b4ef8d3acc880000000000000000000000000000000000009172492bbc11f750000000000000000000000000000000000008964205cef4aa35009fdb22d72f5d4900099fa4b984e35c55009defc6555f8c55f0097f9629c49306f7009bb81c43f592a09009586c23a94c22ae00993c983bb1df6140091b319907e8ac8900951dc400d413017008b89e4f7bf02f060089b53b865948d5a007f4fb601dbdfc6c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨300,119064,0x9bdcf46863fce2b0095f8fca4b18af9b0099f19daf87e5ab40093f811f98ed18ae0097b918119d02527009183f8efd1bd64d009539465980a61c6008d98a8674573a0700910c9b497da6dda008708bb3b3521c6600858fbd5f9b657f50079c214c30dba3dd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨250,120018,0x8d587f3841c9695008d6639cbd20988a008d6f3e11c6e1d3a00891e8efbbf4758700895858649940d310089794579d5ae616367f2f3f541641f4d0081ba776220d3aee00832f2ec19618a690097e142a34b1d3900091f834b6179440a0095f078c4bef610c008ff0275ebd026ef0093aebc5dc76e8ec008d7562ae39130af009125078fb2500cf00898e2a450b6c722008bbc4faa5e53cc8008361561e48996c600814a0b92e0ec2620077311b06a1b2efa⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨199,120894,0x8956d8ac1965e990089640cdbf7397d10000000000000000000852a7343b1f1f1a008567f8ce249d1b200000000000000000367bbc52b21e42741007f0bd03f4c4dae20093dbdb2bfe70ab8008dee07c27c872bd0091e82c24b5d0648008be40d92de618ce008fa7dabb48e015700896d469e2daa190008d2789acf2f9bd2008591210e79c22f40087f913c82fc69c3007f91fac5965928f007d87520039f4fc700735df2e4c566812⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨231,120866,0x856392fe807cc660000000000000000000000000000000000008158f33915112c00000000000000000000000000000000000007951b9d830a2b33008fd79f352372db90089e75b8b502aca3008de4f858364b2090087df943e6501515008ba8bc2a0055fea00856e3888ee7f46200892e05e75f3e8620081944d77fb0bd7200850eb7a2c4a89fd007b6ea3fb4d79d500079a8d718b8417c8006f405dc44a3bf88⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,120724,0x8bda77fe632ee930085e7d904dbcfbdf0089e86d8966e4e850083e0a6e3c8ff2c50087abb0e17c9c57200816de55dcadc1c500852cabab08acdda007d7efde0c67ffdf00810060dda5a7d860075f742702e22c8f007579a1350d9c3670069b2abbee114b2f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,121331,0x7d4b89b0537d2a4007d57eef290df4e6007d60349ef22479100791a122b8a9639d00794e4e79d182cb000796bd61ddc6b09b006f4f8571a3d1bb60071c9b7f0a8e778400732d7f097fac07d0087dcf8dbcc9faa00081e965441c89f450085e6f7c0808b271007fdcc67ac90d0850083a367208bf5384007d65af02b097b6d00811c23e4989214600797e64fbbbef785007bb3d4a9385b3cd00735b90df78398470071399df976686b900672ca3c07463b7c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,121639,0x79463939026d5300079527001fda3bb80000000000000000000751e80826919e2f0075579be6a31c51300000000000000000006b54063675d0903006df662f213386a00083cde0cf0b1c1ea007dd8a1612ecb8c60081d697c81ac83ef007bcc1adc4334297007f96ebb31ef478e00795adb4e0c08c9c007d1b0985b3a1e3100757d2b7143887e00077e44f260cbe787006f790e3431fd8b5006bc057210d92429005be51ca4836b1ee⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121299,0x7546ae9ded00cd40000000000000000000000000000000000007136ca3209f2f3a000000000000000000000000000000000000675dafb4ca3c4dd007fb9f9c492971950079c4384c4161afc007dc408c3f6c39980077ba98748ef275a007b89fa6dd001ff20075506c7f0a28172007915f306ed22b0800716e2c4e7c7e4490073e5efd98e56a4d006b27f492b36cabf0061b66cfd1430f5700536dc46be786327⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,121161,0x7ba91700a32faf60075b324ba80476c20079b2a1bd80a5a090073a948feff3b5ef0077789173596225600713ef53af80e2dc00750287b115f2148006d3cb7dc62cbc7e006f96aa3ae17add300639744b61b1dca80057961b2fa1c168900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,122478,0x6bf4b73623ae32d006d091ae35c17500006d1174771b05446006747bf99f374d800067b3a89dba290b50067e8c8edc8452e80059f73ce34e7c79e005f33b1305211895005fa538eb636d192007792ef5a416793e00719a89c3b88e52e0075951a01790c847006f88504c6c4da34007351a56081a150b006d1724f78a08afa006fa9e843a861cfa0069052c79c159e9f0069f9389da9ce585005fe85735f1bff510000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,124614,0x67b041987f732a90067c8851cd8b31610000000000000000000630af6aeba4bc5400636ed61628acf5d0000000000000000000557b0f615231f70005b3d48539c249be00736b9ab3fb8bd29006d6fae2792d0d48007166a1b1a68643f006b57d44c1e042a1006f23bc7d2017e700067d895be8d2f09a006b6aa8339088a500063ac5570b85f0c20065d7d30097ceb08005bf78fc798d1bd80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,126234,0x6378f93102a75c00000000000000000000000000000000000005dffbabe31744370000000000000000000000000000000000005186dffa29c150b006f3bc2ea009bb5e00693d7d71b1d8f0a006d3358c751ca341006724b2b6ea40f250069ecbd33b68211300638a4d42bff774d0067301acae2e6b8f005f564fff3b0bbcb0061a5839a571718e00577b4dd157eaa760000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127474,0x6b0afaf75c4350c00650b48519e1bba500690102c54f7e2520061e694a57112d010065952ed12750d85005f3f226d1a12a850061e51faf5b35e200059e60f186d723cc005d4058c8dee5036004dd3483001ce56c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling24 : ℕ := 5031739908613307023546610606484437311223161952582276205064
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 5555322336796156524480503144297496042330579516192895964827
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 6112374621001860158157896213667099444144530850423531316584
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 6703914412057928019355078341366801152308808392057378927005
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 7330969846182869925119651569970939778235076466727134002127
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound24
end Fast.ShareR34K1N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
