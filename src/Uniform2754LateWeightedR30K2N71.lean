import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N71

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,71,30⟩
def factors := Factors.ofNum 4255 5077 4405

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33ee6f9f42500600d33ee6f9f4250060000000000000000000d53ee6f9f42500600d53ee6f9f4250060000000000000000000d73ee6f9f42500600d73ee6f9f42500600cf8ea0b8712e40800cf3ee6f9f42500600d18ea0b8712e40800d13ee6f9f42500600d38ea0b8712e40800d33ee6f9f42500600d58ea0b8712e40800d53ee6f9f42500600d78ea0b8712e40800d73ee6f9f42500600d98ea0b8712e40800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨42,65538,0xd5d7455bc42f0a3000000000000000000000000000000000000d7334c464c1e2bd000000000000000000000000000000000000d767fed24d936e400d911fdfbecbdfea00d50a403a229324800d96dbb13fa39b0100d5638b3abfbd97300d9e7bd535a27a0f00d5d7c711a1652d500db447ff35951a7700d734ef1de1bbfff00dba867018b07a4500d7741ed379acfe700dbc98fd3b093fdd00d3206a7513187e0000000000000000000000000000000000000d71f07d29a461d4000000000000000000000000000000000000d77613d6e72ec74000000000000000000000000000000000000d7b4fdc94c9d55500d572855d95ecc7200d54483e38aa2a3c00d5ee892ab66dbe200d5b13f97151e5bb00d7499dfd7b420a400d71f5835f826b2700d7b6044db260a7300d7781afebed1f8300d91c90d245a89e000d7c40534c096c4d00d91f9c3e3469aa300d33398b33f4e3d3⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨128,65538,0xd79ed754865752e00d756215583d839800d7c4180f986812f00d7720371f4a7efe00d7da5fae556cdcd00d7797371053f6fd00d7cfa68f40dd41100d7585627ec2516100d7723894f6cb35900d58a1eb15bf86d200d3b3d2ccf622d9500cfe77c11fc8880e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨417,68744,0xd5ff60f6c68818f00d703074c4c8e72000d70538b77efc9a400d53e40f4cdcde1500d556997239c072800d56478a249018f300cfbcb8dbca07a5700d1bf2586d57150d00d31c9318be23a0e00db8d17e0de2b5b900d75bfc1aff9d36100db70e9781065a4400d73e9dd85abc42000db3fbb6f692121b00d706b73525c75b400d9eef99fb3b29df00d56d46171f547d000d927caad9d5c55c00d341e86c2fa356c00d3d404fb0811e1f00c9f28ba3cb5138300d5fb9a598c5953700d70123fdaf770f400d7035568e1e537800d53b5ab07fa673d00d553b32deb9904f00d561925dfada21a00cfaecbb13e8c60600d1b82ef18fb3ae400d31917ce1b44cf900d9124ffe64e5e1f00d759a26e0a3483800d7ff2321b47757c00d73c6f96c2cc03d00d7bc23c3f0fa01000d704d3e688aff8900d758fbf7dbcf93c00d56a5fd2d12d0f700d59c63ca23244b900d33e6d218cc485700d12d809e7bfe6b700c9d1f527e3c07ff⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨645,75729,0xd506efe2644943700d50a87c61c843ed0000000000000000000d31d5dc9e60aab000d3323e6bd5dfbb10000000000000000000cd4a4ce3288c94000cf3104cd28af1c700db0b3b82e971b9d00d5c4ac7994c9db800d9c06c59572da0500d5746ead14bb31700d9599e4e0fcfae800d50d01a57ae731700d7d44d75cd0a79400d33ff023ad2ba2c00d5d37f56b638f7500cf9ffd9ca20f27000cf4d9c2467a4b4400c7304d108c2762a0000000000000000000d5027c0434e93a600d5060e5157892fe0000000000000000000d316f2664dd99c300d32bb5473b40d850000000000000000000cd2ec629157048700cf222ee7b007dae00d773a40b680f12e00d5be340c65aca3d00d738f423125dda200d56ed9e599160fc00d5e3bbff46ceeb600d508846210251b100d5490f61123cde900d339541d976431d00d3493bfdc4d22a800cf907fb2f383ed600cbc51d3e23739df00c5e2827ff5ea843⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨498,80838,0xd1c4fd1bd780a2c000000000000000000000000000000000000cfbeed8185c7ebc000000000000000000000000000000000000cb1aaf6a6a1f63a00d914c2039e58b9200d3c9bb5c861526a00d7b18e7392850d400d35e0e3ab28572100d733424dee3648c00d1ca8f04a6a320c00d576ca0bdad336200cfdc6f2a325d55a00d340914b89a878e00cbd7a0c259bcde600cb9f01fa6b6f9dc00c33dea6f6f70690000000000000000000000000000000000000d1b6c943476588c000000000000000000000000000000000000cfaba3430698ba2000000000000000000000000000000000000c9ede011b57acfd00d5829a9db5e5b6100d3be8c424c1a6c900d53021d3d128bc000d354bf53b5209ce00d3b07873c55fe1e00d1bc46fe6ec1bb200d30924adc74f2d100cfc8bbf44a8a60400cfc7ae60e698cbf00cbb01371814527c00c91cbbe9a949cef00c1f00858a89431d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨402,85031,0xd3509936af3c78100d1768d563ee974500d1f65d5585af0be00d10d0db83b3ce6a00d14daf80322eedc00cf4189fee2e58fc00cf762d8b146434d00cd2188c5e92d77100cd17e07b275aadb00c78fb1a9a80f7b700c5533048a8c95a100bdbff8c6ff7d9c1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨274,88771,0xcb8948f0f4b770800cb94a9b5844b9fd00cb9c22bb4cb5e0f00c90b1169db91da700c934028d2b51a5b00c94b568f939dab68cc15b02246af73a400c38461e9406b8ab00c5000e2737b886500d35a8c1ec8141cb00cf142b79cc09da500d1e8996f08635a500cd784aab8e9a6fd00d12d3a8321dd3cf00cba13a0fa55cdd700cf3037e0ce4092700c95a242f11ece6200cb80c2c4798650400c525eaa662e918700c3862c72bebdf3e00bb56e39e14446dc00cb8a421c2a415c900cb95a2e0b9d58bd00cb9d1be6823fccf00c90bff46b6af0ed00c934f06a066eda200c94c446c6ebadfc8cc160fc30d2e496000c38660454d72f4800c5010d553e3c3b400d1b83c7587f86b700cf14c10658ccbdf00d1382d53415ec8500cd7918d7823877300cf82d2ca79c646a00cba2333adae6c9700cd8a683c176ff3000c95b120bed0a1a800c9fd06c7d35c69c00c526e9d4696ccd500c1ffc8a86ad98a900bb5a287a6163947⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨384,91452,0xc7f270f633f9ae800c7ffe063ac9ebf90000000000000000000c5602f5ac29409100c590e84516711dc0000000000000000000bf317923efb546000c11658ba76d7e6b00cfd128d9f6b92d500cb6e4413c45db7400cf3e83e71b8331b00c9e45a5106d4de000cd7dec8e8d19ad900c9049c36fb3678300cb7eaaf2ea557d100c5b15340e62ed0600c90455f96c18eec00c180c0ce82921d100c11c978fe018b6200b7e0d1270e97fe40000000000000000000c7f477047af1e6300c900f61a83548d90000000000000000000c56178139dac6da00c592440fc0c1cb60000000000000000000bf2da0e5de4971d00c1167efa70af09900cf2814093b81c6c00cb6fcd617a79b2700cd97e41011649c800c9e657827aa832100cbeb27420aab40b00c905a41622e7aa900c9efb73f5edf73c00c5b2bb2562bb47200c754ff7542b626200c1811729070600800bf78354444ec80200b7b453ab2bb4bbd⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨473,92533,0xc5409a6b2980ef5000000000000000000000000000000000000c1e8c87764c9b2f000000000000000000000000000000000000bd0cbdca3d60f7500cd293b4a7319a4900c7d1d88494280d300cb93178b12668e400c731525b2faaca700c9e07b6eb87f8cc00c54732bb41f073500c7e2b96b5e2212c00c30ed70a758d53500c54cd7175a140c600bdb741a4119703f00bd70d3ae3c62fa900b518c259a0d425b000000000000000000000000000000000000c5492f78709e7a1000000000000000000000000000000000000c1f7a67c7d36a88000000000000000000000000000000000000bd186a915ddaf1100cf4cd34c15722eb00c7ddb3aa66fe82800cdc35cd4d1d2a6200c73906852ca7ef900cd0d029b5963c9a00c54fcd023d6938000cb0e43f7d0cfeb900c3165542049611500c774b2b93df583100bdc4e80e0a1843d00bf9cfe8791ce34e00b50fb8b755ac9ff⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨942,92905,0xcba2de2c9c08ac700c532bdbdd26ecd200cb1ac5d9709486500c390c06bdbeb83300c94ecc94e9e239d00c1ab62a6f25a0e300c74b2e21c10702f00bf5899be73bfce700c3b4ec57d92801100b9f8e9833ac6b6800bbde8036a7d7e5f00b15fe96860e1005⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨600,98219,0xbf1960e8d2adb5b00bf21db03920f78800bf276c46c8ce8a600bb6be4caad0af2f00bba07a9bc703e4800bbbe70f7d2fb6e100b5110b82cc15d3b00b7120f936c4555100b7633e79f249bbe00c75e45cee3a796900c1e403c57c926a200c5beef208f84dfe00c12a1eb3135de1600c3f2ee07a62c31700bf2b374c5f9ec1c00c1cf843f65bd52b00bbd1744d9df65a400bf1e06316594f7d00b794edc8cf8183c00b74f4e0bf02ca2b00af0d2f5a3f6673e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨336,99313,0xbb6cf40bc78db4700bb76b1ac1a3a2ba0000000000000000000b7f54e6a9c6bfc200b91ac7713a5f9350000000000000000000b1c210dcdf8e33500b38c569a1acd09a00c3c9c34f5fbbb1100bf364a638d18b2000c321645481bf40600bd7b6ff4c24592900c14273dc6b1362e00bb7d78e81c05b7500bf31060b091028400b93020ecb058d2b00bb95160aa97fb1600b50dcc9618b1ab800b3cf451a9a2e3ec00ab51fb080106c62⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨389,99481,0xb7e72d0c9b8be30000000000000000000000000000000000000b566ca0a0d6673c000000000000000000000000000000000000af887f525ecc81500c12a60353bf2a5100bb90f217996a81300bf7947f5187f86700b9eb0ce64ee897200bda6285c0da4f2c00b7f0cb926e2838900bb924f4a758460e00b58a9b038be04f800b90bb5d5af0fe9300b13a1955185d7de00b127a8ce94a305b00a78b4132ca42b40⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨462,99779,0xbd8a7d36cfa202500b906405bc7ec20d00bbf0db184c61bb200b73fba2fc28878d00bb13e7d0a5e033000b53fe77467a939200b901bf0bb2c377600b1e68378fc8604b00b544dac7596ee2b00ad4afaa3229f86600ad5e98f284cd32400a3a13de6fc87920⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨335,100947,0xb178d078e1554a100b184226df3105f300b18b91b996cfb1a00add75c01667a56e00af0e13e56342bef00af21ad5fb9103ae8ca74a587de56624600a95086a82cfe55b00a9b6fba02ceccd100bb054df64463f5e00b555f1f02d2383c00b9446ad4678af9b00b399feaddb467c200b7607fb80db0f0b00b190a26d6ae11dd00b53e44e2f8290aa00af2e1d4913aa1bc00b17a984776ce06100a9f5aff90ce621000a9a2b906a4d9a8c00a1395581f28051f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨305,101891,0xade5c340b1b21e700adf2cb86563ca2a0000000000000000000ab42a07d1c610fc00ab6c77aff03dc3a0000000000000000000a517f9b2d15892d00a5eb4efb7d308f000b751386f236e0ba00b1b40f79cb36b5f00b59f802948fbfe400b103bd349e326bb00b3c2a72f4dc133900adfbdd09a6a553800b19dfecda5e716f00ab88475a6ee634b00af098f0279665cd00a74f2c57ecbf63900a72688c6406e679009da0bce47b64d5d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨363,102038,0xab4280884056a0c000000000000000000000000000000000000a7cd0f3f65d4303000000000000000000000000000000000000a1eef2dcc63c2bd00b3b49e24e54033b00af180dbd904680d00b30d0ddfbbd32d500ad4e30ba23f88d900b12521878c78c8100ab48eac9cee92e900af0fa70f4860d8400a7fb8316ef509bc00ab5f1c03a4c927100a389159b49e69de00a3812a7eea3c9470099ef00c1b53d51f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨436,102276,0xb11ed0d6f018ed700ab6c61ca353c2e700af606724a61a28800a9b1491171baa5900ad7da2cffed93d800a7a69500813c5a000ab5ba17e342ed1900a53958c862bac6f00a7abfa7bfbccb71009fa4d73c6aaf642009fce8917747e08100970ae51f05889bd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨310,103342,0xa3f2e48b5e3d08e00a500ec5261adb2c00a505d56a3288c4800a13285a2b8dfad900a15ed4c98736bed00a17813f5d25cb908c99b026df23ae203009bb1695bf9043d9009d19d7c8404199a00ad7a8cb43e729a200a7d9e3c5ad5b5bf00abcb2e71cfcac0f00a715936358069bf00a9e79e6d624497900a5092ddd284a5c300a7aeddfc34558d300a188194211a3fcb00a3f8208d47ce0ee009d41b51573e3bb8009d1a593b41ad07d009397162b15fb410⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨284,104144,0xa1436736b1ce30a00a14c061eb5ac3f300000000000000000009da745d01bb2532009ddd677eece1502000000000000000000097727c6406a09bf00993ffcba41725d200a9e8596828bb6d000a52e6d52fedcee000a926764d9b94c2800a360b25263d0ea600a738d92a3e768f400a15205b9c9b644800a51a00151ab61fd009f00b065bd5445400a1646d83258e0880099b254b5495035d009990f4537399f41009111f1de273ca1f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨342,104152,0x9db080a91d5dc7c0000000000000000000000000000000000009b30f40634a4a470000000000000000000000000000000000009549807c903258600a73d10f0c38233800a18600ac994316800a57f014d5d9d180009fc847a66a3027100a399696b6eb485a009db905b43235e1300a174e40f1900518009b4f26d5efc7315009ddb8f70c8341fb00970239af84fe5680097088892d15ae55008d494183441f2bc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104288,0xa3a2a2b9bba1dc2009dfe6db96d9079b00a1f8ad2bf0a99a4009d29dbb28bcf89300a10c70c3696378b009b1dad380ffbcca009de15782ad959c20097a24035eae1493009b2518fb7acfa6f009319a608c87e3d8009340dfacc53e75f00894de10c6b41df9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104956,0x97579bc2027a402009761494f0d19023009767beb3a5259430093aa96276886a500093e3a18ba08341e009501f0927bbfc25008d29a7bc68b9b26008f371a28852e1af008f886792293e38e00a111d244e4e7ccb009b4d0330bc23aaf009f473b3ca1e697600998078159c5b4b0009d573b71c24162d00976c05a15d6cca2009b2c693e4eb9b6600950c12b1888fa4100975fcd57df376c3008fbbf861dbff714008f75c5af8d393470085fdd62d7fbf322⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105184,0x93c263f58a6d80f0093cdd26e9e0bcab0000000000000000000912ad0b3480ec7a00914e849508f1d5500000000000000000008b0728685d357cd008bd0db909f19e82009d5d7033436d9500097a896a0a93443e009ba1983fc9744430095eafa241d2ffbd0099b9149e64992220093d5a684ec5362000978c74d9bbf484d009165de3c51681350093f7c167f3a59a7008d33d797cfd4d20008d0cc7dc60ccc0000835f21432253ade⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104611,0x9123139273e61e70000000000000000000000000000000000008d9835e817e28a3000000000000000000000000000000000000877e1494e47502c0099b36ef9241eb01009508b3a60013eb60099057d05a54f729009334013f2498c66009716494acc41e7d009128b59ae0116e20093f8a9432b37387008dc0928ccfa414000913eb680e6de87a00894c12fe8d4c92e0087e9fa5ed9e3f6e007b9d9c61756487c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104572,0x97069a118f35a8500913ef3409476ad600953ab72ff7d0c95008f71c6c222ea3f200934b9ca3b4bf6c6008d5da16301009b3009123ad0573b8d590089ec11180936a7c008d4cde80d1289720083e3516e0f663db00812fa801489809b0075372977ef3dc5c⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105960,0x895b55a832eb9c500896b7ffcfba22be008974a71ff01ddff0085585dda6d8de990085ac318c334996c0085d5768ebd86efd007b40c1961ff8026007f72af965f37dbf007ff96a6bbf05c920093351d6d181594b008d755df54bff0bf00916b400f87c768c008ba64ef60383134008f700b7bf16169100897ae3b0c241396008d2c9c0d5a01ddb0085ef890599b7f89008922864820e51430081248897198b15e00792de2ce6239f3b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108030,0x85712c8c77328f9008580601368feaba000000000000000000081709276bfb138f0081c5a94ece73b64000000000000000000075e336de7db2f93007b7e3d5d7535a00008f56ca5ee69181600899ab4fe8103392008d8a73d303d8c660087c5f1b3a0dfaae008b85e1a3d91dcf100858a7a0a258f36e008939fa87b286e770081fa2d044dd5a580085414249c53ab49007d2e1b3f75d01ba0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109398,0x818837cbbafd7db0000000000000000000000000000000000007da30f012b364ab00000000000000000000000000000000000071f24688b456640008b6c60a7acb2eeb0085b241d8be8574200899e0b3c44efc730083d9b7245c71fff008793c05d5c70492008194d2d595bb4a30085415ba57d75309007df42a4f25994390081454dc68d02fa20077c8f57393f33610000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110553,0x877854302a191ea0081be810f4388ecd0085a628a284c8d4c007fdfb5c6e04752600839294ff48cef68007d8c7a4d0ce1acf0081315b744962c310079b14ad195e7330007d0bb3433956893006f29d6a644f45000000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 531056728835598906072620866990897968796164008944666969867511097

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N71
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
