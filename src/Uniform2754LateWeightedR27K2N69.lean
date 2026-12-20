import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,69,27⟩
def factors := Factors.ofNum 4259 5102 4413

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34078fafb9968f00d34078fafb9968f00d34078fafb9968f00d54078fafb9968f00d54078fafb9968f00d54078fafb9968f00d74078fafb9968f00d74078fafb9968f00d74078fafb9968f00cf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨44,65538,0xd5d5507dc0e56ca00d5d60ee135518630000000000000000000d72fdc5b325d6c500d732706737542570000000000000000000d752d5781d7343800d766a54d9a3986a00d9114e87f7612e400d5099642dad5e8100d96ccfd77f4dcac00d562a71d688759e00d9e67d5da714cb600d5d690971287a9600db439dbe95f272f00d734133eccf1f9900dba704f5bc6a07100d772c54ec65316c00dbc6e2d23964ead00d315e59b53d6f0f0000000000000000000d71f5fd7fedc8e100d71fd66b0faea140000000000000000000d773d63686738c800d7770c5eff225e50000000000000000000d79d0c909a4e04b00d7b5ba11a61979700d57369fadceb14e00d5457429148e49400d5efb8eb51f862b00d5b27eccccd63dd00d74a641d22724ee00d7202733c3a408c00d7b6f915567b50d00d7791615479f55f00d91d06fea92b2bd00d7c4d46f1be7d0d00d91f3564b77375700d3296bcdfc7a441⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨56,65538,0xd73a2d1f8676886000000000000000000000000000000000000d71b56a17547f96000000000000000000000000000000000000d520ce8bbcae3e800db3686845191ead00d71d834fbede18300db51fbb5f7d015f00d734cfb28e87a5400db62120a1ff2dff00d73b232f33fae4200db591148bb740eb00d71faa703d7af8800db13b37cd1bbf9500d54beb88b9785c200d7537c1f86aeb7c00cfa43715cd58c6e000000000000000000000000000000000000d780b6546899c58000000000000000000000000000000000000d75a7f0da524680000000000000000000000000000000000000d55d77bc9b63dd700d7ab0bd3cc83f4d00d75de3704f3b28f00d7d16aa5213944a00d77a5b7f9b8831e00d7e84c0cf23337900d781e8d32fdc03400d7dcf531a56559600d75fe2f1d6c2ed800d77c520137a970100d5932b783ac41f000d3be181ccb77e0500cff11b13e0893a1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨162,68748,0xd7ca057409619c300d76517d723218c000d7ab8b91e12907d00d747a6a76b898cf00d7751cb7018b3fc00d70f62a180f0a7900d724beb077ef48e00d57cd8ebc90455300d565202e5245a3500d34443b669ef9b800d1315a1adc7387100cbc572d3679416f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨350,75601,0xd50d3c6a690ea6e00d51209a1dfc6a8b00d51530f258678f500d31a16532f2d8ed00d33503a902f52fc00d3445b637aa0a6800cd163847458049a00cf440db66e355f600cfa86e93787faaf00db14c2e53696d5d00d5d50ca252c0a4d00d9d0ebec348e8ae00d5824d55e53ef7d00d966883059a424600d51756f6ea70ac200d7e5c421c984a5b00d34e17c8c03b41a00d5e9bf736d03c5500cfe5dd45356b03400cfea8f4cc7e00e900c747ad07844a8cd00d50b476778d1f9f00d510149eef89fbd00d5133bef682ae2700d31778e295a34ec00d3326638696aef900d341bdf2e11666600cd0bcfb8dbb388f00cf3ed96f394eff100cfa33a4c43994aa00d782c04053fde8400d5d1ffdb9e96ef300d74609d77f16fd500d57fc1a1ba05ec200d5f847a003e456e00d51561f3fa33ff400d5571587856e56800d34b7a5826b101900d35ae428751ee8e00cfe0a8fe0084a2e00cd4467bfbd03e6900c734be147751f73⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨514,80492,0xd1d9ed0d96397c300d1e1fbdb83a13320000000000000000000cfcb9a354bb23c700cff42e09b44e3ac0000000000000000000c9c6394769f00f000cbbbc39fca5e62600d92015e6d35d20300d3dd0f4692d1d9c00d7c586c05ebf92500d36f0f8e724628700d7449b8ca06cd4c00d1e78dd1856583000d594aa53349c02b00d1077534e0a7abc00d36db2ca4f4268b00cd350d88b6e4edc00cbcd370352e934700c39dbd2aa7471540000000000000000000d1d20eb5da6d1f900d1da11edcd57e3c0000000000000000000cfc1379b2c4e89800cfe995c43ccf3c00000000000000000000c99e7f85ca4885a00cba64c61b6da5b700d594513c4be923900d3d67b843d7bf0a00d53f920066f4fd700d369bd2dbb5504300d3cac3251fc380d00d1df9bff1b9600f00d31f3f1f034b06b00d102180ae58784200d1048e390e8ac5300cd29d456f0b406200c93db547f8808ac00c3511842dc817d1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨486,84027,0xcf767ae7304512e000000000000000000000000000000000000cd5996c5e6d99de000000000000000000000000000000000000c78e45dfb69cc3f00d5ffd91a924676400d1a106295a5e46d00d5811820c67c3a000d131b45667c09ed00d504842fe9c089800cf7bd059bafe0dc00d32dfc1c1e33ad500cd73d8914d2778900cfe70fbef6df53f00c956c3bf9d57bb000c9232977feaa34100bfb88fdb8570976000000000000000000000000000000000000cf6b22043545c4d000000000000000000000000000000000000cd4b0fc27371dae000000000000000000000000000000000000c75c76ed7220acf00d3683c28ffcd9b300d1973a5263423e700d31047c84dfd59000d129e1e70979b6400d1719776da8bd8f00cf70654b7981d1500cfaebf059ccdd5300cd64faa989c63bf00cd5d4f745afa5d700c93b158021c592e00c593c97fc1c18ca00bf5afc0b575e16e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨414,87115,0xd11d9b36d10407b00cf3943c8680965c00cf9fa9c420d6f1c00cdb640cce77174700cf0c0552f41c5eb00cbfa400427e689000cd22b8e5c7fce3900c9b56297dc222cd00c9a1be5e059678e00c51bedbe244562700c1e0146c5b5dbf700bb3267947acfae0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨280,90179,0xc92a72f128a59bd00c93367f57834f2f00c93949f25d861c500c5888b087514d2f00c5c6645ee9a2bc200c5e9a1fd9627e6188bde943a821846a600c113262f938321800c16b0a927c33a1600d1146ddad391b8a00cbb5ca8527867b500cf7f52d3f9c0ae000cb24fd4034723d700cdcf33a4f529eb900c93d4bf7585a14600cbc8ca55f07cda400c5fffec979728eb00c917396442493fd00c1a0d4fef4d8df000c10f5b7eaf2a90700b7d3ee546eaf44700c92b3080144186f00c934258463d0de100c93a0781492207700c589eb9dd4eb34a00c5c7c4f449791dd00c5eb0292f5fe47c88bdf1bcf57fc4f2600c1148f4522032c200c16c73a80ab3ac100cf6082babcebddd00cbb6b6de1c1175700cdebc9b17ac2e2900cb259d5c6d66f6200cd2aa03b51196b400c93e098643f5ff800cb29675eeee8f4c00c700afaf6ca478200c7737999140b9e700c1a23e148358e9c00bf65b341fa8b3d700b7d8669263ef854⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨381,92456,0xc5712950c12904600c57b7ae358f4e460000000000000000000c1fc11aee8cb57a00c322660fd57a75c0000000000000000000bbae9666a1abf0e00bd87ff8551ead9c00cd6539cf184ccb100c91805686bbb7e100cbe38750a8c22ba00c76da31131dafaa00cb1dabf204e292a00c582a8f9ce6718700c9193372004105400c33a9b7e6e1afc300c575585ef0f09e400bf0f8434a0bbecd00bd8c00c8b581f7a00b5487796a724ca60000000000000000000c57af39fb31f6cf00c5854994795e8380000000000000000000c306c9d34794d9700c32b352dcec342e0000000000000000000bbcbd7498161f7a00bd9b35f0c7c31b300cf91181876d8b9500c91e96aa139c18200cf0f741f503dc1e00c77644276e6549a00cd40c0bf8d5c25900c58c7aa777b304400cb3bbbb3502901500c343739459f382a00c7a3316919a72ac00bf19417303194b300bfbca2215b4c1d700b5413f08f99561d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨797,93278,0xc1d21bd58539d23000000000000000000000000000000000000bf5c6a1e7dc2eca000000000000000000000000000000000000b977238d7e5db4e00c9bc03fe55af4d600c55ac768a17a34800c92a6e74c303b0600c3c237825597b9a00c75fc39bcf6e0a600c1dc06198beaa0100c55cb145ed24e4d00bf837218711a5a700c1d88894e17efa900bb338c2c600bb9f00b9f9e17bc29b3ad00b15efd013a50bf4000000000000000000000000000000000000c1ebf1e3916ed65000000000000000000000000000000000000bf75fb004ec68ee000000000000000000000000000000000000b9b41f0258b740800cbf28abbe15504800c56afae83e6d1db00cb4f146539b674300c3d8294e77f16b400c98af63141b71da00c1f60561ecf201200c787834af3741cc00bf9d7f21816c1f300c50947ed54f801100bb56011e0a86a4c00bd1c008e32a895600b1caccb78079e30⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨880,93487,0xc93305062ce419d00c1caf205cd3c6a700c79bb949698c3d400c12aaaef600683900c5e3432f4c2f64500bf3d57e10cf9a0100c3d8ff56c40ca8e00bbffe77a0dcc5b200c13362de970f3a600b77feab6e2d5e6d00b938deee75b301f00af01adbfba81868⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨535,98525,0xbba386a0d0a346000bbb0266db6c039d00bbb870fb8d65af600b91032baabf445a00b937544d8c881ac00b94da02e05b7ff100b19c0b7ee766f5400b398d1a92999f4f00b50a323f7f6072600c50773029c6665900bf6a2d44b5e0c6e00c34f33b6ee2382100bdbd0405f96a4dd00c1757811cf738b900bbbe1710825e64800bf5b0a3692ad97400b95bc63199772d900bbae904e386dfdd00b53002a3a79b18600b3eae7717ce473100ab8387ed15f8402⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨328,99442,0xb910502c7384ec100b917926a048ed380000000000000000000b5765679d5d127400b5a64372c0a2a3a0000000000000000000af4ba2fb6aecb8e00b124d69e0fa38f100c156d29959675c800bbcf73be1a5238a00bfb0fd59658fb2600bb1b1f226e4309b00bde238fcb8773bf00b91c9f7ba63d34100bbc84b10d35817b00b5c61c072b0a69f00b92efecb5af7b4d00b191157e8a0986500b14f803d025507100a7e761ea2ea7714⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨382,99567,0xb56b046c69c24e4000000000000000000000000000000000000b30aa0919dbb358000000000000000000000000000000000000ad1ecef8eca1c5200bdbe94a5596ed3700b92b51807a215f000bd1a179b4d5600500b76e4791775fc9b00bb3b5b8ff6d2cfb00b57230e7307e41c00b92c198212d4bb200b3255a6ba98a44c00b58dc0816615db800adcd616597950b900adab35723ea9de900a519ff1802a20e1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨456,99908,0xbb26c81bc40e28900b586fb1aa80e4b200b972b7913ef5c4000b3dbe3d999b380300b79adb740af565200b1dae4d8553b21700b57e7ad57106b0300af6723a823f3f1200b1de65f6840681e00a9e11f9cde2602600a9f67818403765800a12774d5d9d816c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨324,101147,0xaf160eb8187000c00af1e75b6036ca3800af23fa6bc1b3d1400ab5913cadc49c5200ab8bdca199a636400aba8cc54f3ea51e88a3dd3eb3ed5277900a5e6bcfe7f63dc400a73dd6334e5f06300b78547ea027ccab00b1fc1dc48bc27e200b5e23355d97af0100b12fd8bf7d8860500b505232982a51ca00af27bce4079fbaa00b1d54cb5aa9fd3400abbb28fe365aec500af14971f5827cfc00a76b6958743e2ac00a72d41fee3e9d94009dbcc978162cb20⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨298,102138,0xab643497db6160d00ab6dd744826b0ec0000000000000000000a7d56124ea9459000a90975f64df5c940000000000000000000a192eef542d8d7000a361d91743fd4f700b3f3aeeac1be41000af4245e10511b2400b332ffe667aeabd00ad7ec5728cc0da500b14bc1f891bcaca00ab748bd1e00c2c900af2f41d28e57c0400a91deae70aacf3d00ab820af419abb9e00a3e3becd3eb333800a3a553b793b92ea009b26a81998cf5a6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨357,102300,0xa7d612198ef80a5000000000000000000000000000000000000a54dadba88fbfcd0000000000000000000000000000000000009f62062aacaa3b500b14169e033779fa00ab9b585c64f796200af8b00bf3595a6600a9e958d362672b600adacc738bc21ae600a7df82a245bc10400ab8b826c11b7f8100a56fb5c94fe91e300a7fbc3df57ed8d000a119f71eec3f23300a1111066e28122d00975b4b2750da783⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102530,0xada35f73dc8ce1b00a909cf210c2d09100ad00eeb5cc5417000a73b231fcc5cbe900ab1545f5d4fc02500a5320db572392a000a7f6dd56c8c9ccb00a1c3103af02dd6200a5336fa8f53f113009d2b643344bcb9b009d44f05bd7b51600093567549381018f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103253,0xa169b5a2afe440600a17413e81b691b100a17aff3bdaf1da8009dc21ef60a6a066009dffa4043ce9e81009f1135a43b532be00973251ab2c4d565009945a82349345c400999c14b8450ff4700ab0e6cb0d3f7d9500a555d6f35beff2700a9483c9e7c800cd00a390938c6a49ebb00a75ce2ea8bad3aa00a17f94431a5fcd600a53453248c994bd009f1c2346ced999b00a169173dd2561a80099d2e5225d15fa6009971ea963687bae009102f996ab6e63a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103531,0x9dd20d29bde9d46009dde27b1844d0ad00000000000000000009b35d762cd75b15009b5bf75a78ca8110000000000000000000950ad1befdf98b60095dfc9105def4d800a753ae486645eb000a1ace70a17c775200a59c13b10e318d0009ff71ef59e13e3700a3b8d3a91f69b91009de6726fa5b753900a1900a81d6c25a5009b74e9088786e2c009dfdbaa32b52d7600973f99a037f0c43009706c1d0ff282ae008d606383479b82f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102992,0x9b28d3afe1cafaa00000000000000000000000000000000000097a21af9d3dfcd0000000000000000000000000000000000000917f3c1a9c36a0100a3a0d913c8d8c54009f07506b22a775400a1fc2b305e0879a009d36ca2b87afe8600a111e7961699ca4009b2eb5fe84b3307009df5d92eeab9e950097ccc32c4440837009b3e7f27cdc41cb00935387968db26d00091d5fdd28efc0bd008585cc762b904f9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102935,0x9ff030e7874b07b009b39252f7836235009f2ddfa1452e816009970618b40b6839009d425a4332e001e009760653da70610d009b1ea18977d47d10093f347e718e1f19009748c87a425e911008de223514273b61008b138d7d7184031007f19e421d676fa5⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104271,0x9359c8d92fd1b1b00936a13e8587c5720093734d9329e5b06008f5844ae33776eb008fad52fdcafd87b008fd732e494ae0ef00853d8b14550356e0089712c60799a52a0089f792fe51116ca009d2081dbaa80b3e00976a2e368578fc9009b58572de0e2a5100959fd36a6b9f166009961b1d02e75fb100937996c45b4544a0097240d3cf46fd71008ff1a735d222b8200931ad8079839a37008b2383fb74d1793008306b1ed480a48400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106277,0x8f6bca447f39c87008f7affdc2a7e96700000000000000000008b6ca31eb2b568b008bc28b236f35bd800000000000000000007fde5fc65a4060500857cae15ee033fa00993c6b1ff5a6a6c00938a0f2927773a5009771eb7a17f82cb0091ba3f0e939ffda009572cff0213e65e008f851ab6437fea800932e1b0bcf75feb008bf78e563e04304008f36eb16c4ad06100872d01752149d020000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107596,0x8b7f371fa996e6f000000000000000000000000000000000000879c6275d15d5d20000000000000000000000000000000000007bed48d194fe20a00954cef4658de2a2008f9c7842b9400a500938079fc4c707e5008dc90a3e084c6ad00917c704aebd6151008b8bba78975881c008f32b894ff216b50087ede0121887c69008b39a2de57ce69b0081c7181f42bbefd0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108686,0x9154be8633c37e8008ba4565a7ee702f008f84ad08907befc0089cb02d1cb7412c008d7873d71dbec28008780d4de6aee2c3008b21b0164dca5cb0083a95a701cf9c620087017d99c6feda2007926dae8ea1ffa10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 15429219725412324123372038564072693454332660413922216010518264136

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
