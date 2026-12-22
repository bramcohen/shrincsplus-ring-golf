import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,59,26⟩
def factors := Factors.ofNum 4282 5249 4457

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d349b4c39812b0e00d349b4c39812b0e0000000000000000000d549b4c39812b0e00d549b4c39812b0e0000000000000000000d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨57,65538,0xd5d0021d6004fc7000000000000000000000000000000000000d72e2d22b12e3fa000000000000000000000000000000000000d7600721fd3291c00d90de1265da22e800d5064452db6a13600d9683838bf95dff00d55e331fd1f205900d9e04141b08775200d5d083d33d3b1fa00db3f3b0566076a700d72fcffa46cc13c00dba03d2600f6ddf00d76c2723294c21e00dbba0cfe8cd9cbe00d1c6d30f275915f000000000000000000000000000000000000d725054b1ab6071000000000000000000000000000000000000d77d69cf918fd13000000000000000000000000000000000000d7bb3864662953200d57952b2c0578c400d54b70302b5b8c900d5f795cd81cc1ca00d5ba74f949e509700d74f8d615ab399700d7255867aa1b9f500d7bd7d5b8f99b7b00d77f828df6bb62c00d92080028e30ebb00d7cac227e6bcd5700d91e830aa252e7200d1f11edcffc8540⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨159,65538,0xd7a0c38383e880a00d75811729cff15c00d7c53b7cd22b3b500d7733028e259dba00d7d9ad42d77c58000d778c427c93d61900d7cb1550d222f6b00d753b9e97cea42c00d7658c65547503600d57086e5fb4770300d354718f4a87b7400cf5afe2bac893fa⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69094,0xd5e94a52536d70f00d5eff4da347d40e00d5f455a728e100c00d52640061d96c8d00d53e451120d8bad00d54bf4b52dc096800cf5046b959d317d00d17a53a7e5c061900d1ec682b082aa1600db853663ce9974000d7547ca30b75ac600db672e3a9020f0f00d73562da643a7f500db33f7b80d922ad00d5f7513f35a965500d9d3db590dd06d400d554a3fe186a21500d90c3ee6c34da2c00d3191cc94c66c1600d34ee07c458ca8400c95a0c7c991e9e700d5e66c70086eb5a00d5ed16f7e97e85800d5f177c4dde245600d5241694f0d606300d53c1b9ff417f8100d549cb4400ffd3c00cf4658755c9342e00d1755c85e72077100d1e77109098ab6d00d91612d7732643c00d752ade08b1fcf800d9016400086ea9900d733b74b0d4d6a900d7baa11fef7c05c00d5f4735ceaaaa9f00d7518c98084bbe500d5527a8ceba95e900d5839c92bc7ddf200d316a1384d16cc100cfbf39f0868307c00c945865400f1a2e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨604,76369,0xd3ded61d6ade01c00d3e5c3ebba820130000000000000000000d1f40ed30d5775700d30dd5e41933afb0000000000000000000cbe405d836ced6500cdeb544e49f777800d9f7ed34a099d5600d5a97c7e83f0b9800d9a274af4804c1300d55a0a0fe76aa5300d93db39b527c84000d3ea8ab15e26cf500d7a4db781486fa100d31ad81ca45d53100d593dbbac1e85a500cf59ae3d8d0fa5f00cdd0879a49a547b00c59780fc9c2dad90000000000000000000d3d86806a025d6f00d3df4d58a5a8bcc0000000000000000000d1eb1055b0054d300d309407617a266a0000000000000000000cbbfd085de940a800cdd7b21d4ebb41100d76a7dac1f655d600d5a4af0fb99fbda00d72e2cf8c57124400d555f03a7fcf00f00d5cc32304c5a1d100d3e40e5651ebe7f00d5322ac3718506600d316349abd9bcb700d326b26c33908f400cf4f6555b5ac26c00cb471a33bb8ff1f00c54c1d4c570f389⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨485,81612,0xd189b018c075c6f000000000000000000000000000000000000cf7647b84502bea000000000000000000000000000000000000c99207d43a1757c00d7f36715f1cafc000d39b6f345d53bd100d782b1d6204ee3000d336a8e5a1051be00d70dacec4fd75d000d18ed60b8cfd57400d5417216177a2e500cf913854cefbd6b00d307d391fa0d14500cb6c79c9fe1df0800cb15e5c5fc16f2d00c18fd52bb872a52000000000000000000000000000000000000d17ff6a84b2b2f3000000000000000000000000000000000000cf697cbb74d01d8000000000000000000000000000000000000c9655cde737bac100d568e02ae410b5c00d393827ff96340b00d518b34d69ac1c700d33026f13f893ac00d388d971298616d00d1850df416ebfb900d1d6e1346ce584c00cf8422d937d5b2200cf849bf6af2753200cb53929815909bf00c78b3f7a897184d00c1438d8aa65ec12⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨445,85852,0xd32c953b8de50a500d144c5faca3ecad00d1bb4bd927b27c400cfccc46be0d45b600d12164a4468f1a900cf0db8ac0bbcd8200cf3c1b5ec516d5a00cbd43a52b93149000cbc0b4cf240185300c71a36f3937a93500c3b6e9ecc14bddc00bd060c1eaf39b18⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨307,89706,0xcb38ee8f2b730d700cb4279eb68885e400cb48bea6130209a00c790127712d14b000c7d2484ee17137d00c7f80218f0c909974bfb0f50ff67270700c305fd99ea9b09200c35d5a281a7608a00d32100913cd624900cdcaa88c21cfe2300d1925c9d5c798a500cd33ff6e25970e900cfe6b685d04102700cb4d03f0a12a5cb00cddc7730155bfd800c907f94ac707b0d00cb1883b8692e67d00c392d173611e2d400c1d07980c11daee00b978228135a890500cb39b364e217e9400cb433ec11f2d3a100cb49837bc9a6e5600c7917dc405597b300c7d3b39bd3f968000c7f96d65e35139c74bfb95995348817c00c3075cc9c4c7f3e00c35eb957f4a2f3800d1764cc95740c2600cdcb9bab094269e00d1062aeaf5f024a00cd34a53663d69fb00cf3eccbe9159c9f00cb4dc8c657cf38600cd3b5d84b22fdfc00c908aef1404bc8f00c97c7c086d759f000c39430a33b4b18200c13768d0b2174d300b97bf81ca437d59⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨420,92590,0xc777400357cb5de00c78220adac532270000000000000000000c3f00561b88829900c51e2191b2d1ffa0000000000000000000bd69da3342b5c7000bf65160aabd815300cf7235e1a81f54600cb2202dc05c8d2a00cdf37658e8c926100c978f6c8f281fee00cd24b671317128100c789b2c5a9185aa00cb1b3cca2a2788d00c53788cc147ab1a00c76989eede37dde00bff90aab34ca02000bf3f34d44b3fdeb00b5ed6c574f22d7c0000000000000000000c778e0faa5e85a200c783c6323c968390000000000000000000c3f248d6744ef0e00c51f51dc30dd6c30000000000000000000bd68e421d21b56300bf663d43bf9d44800cde08cb189a6d5600cb23398af0dc70f00cd4633ba449feff00c97a89e5603b67200cb801886133f45700c78b5b641b5725b00c976b01c0a1931600c538c2544ea3cf800c5e4c9a74e8b31700bffa7417f73095d00bdaf00485a3f34c00b5da5dd8262f110⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨457,93848,0xc3c8c5723b8db03000000000000000000000000000000000000c14784e5a79dbb7000000000000000000000000000000000000bb32d9dfd156a8800cbc132de009129f00c75deda3427f86200cb2b7e18bebe85000c5c1f392fc712c300c95c4788259077b00c3d3011c974afe500c751bce8804a2f900c16f81401d09dff00c3b72d72feb474e00bd0ddb71e08ba0300bb851638db3135900b31968b320ac849000000000000000000000000000000000000c3d4145deaeaf4a000000000000000000000000000000000000c1513fde71b4fad000000000000000000000000000000000000bb446374c79a53d00cf00360767cacc300c765e58265f744a00cd55a5302a5745900c5cc389591582b300cb8d4c798719f5100c3de5868e49ecd900c98146071998a0900c179556acc0cf2b00c5f4fd90961dcac00bd1780981599d0100bdbbd9818bcafab00b315348110ba82e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨980,94323,0xcb31287f068ecf100c3b1d3a83d3742400c994c58e22fe8d100c315d1568808b3400c7d326d06e6526800c11eba608b99ed300c5bd83d6677ab5500bdb5b3e1e4a477f00c313ed8ef6af0cf00b918ad2d31f203200b9ea6ef5dd7107800af409f117ef97a8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨587,100200,0xbd66c45040e7af800bd725be4c3d50cf00bd79f8ea54e5fd500b9ae7a64a2920fd00b9f21eee7dd31c600bb0c54d45a1e1ff74b31abe5bc797e0700b520e8ef50652ca00b57bbda316fbfe800c5e4847cdd2bb3000c14af2bcc65050e00c52e18ece8fd75500bf8d5d23022da4b00c3469b2695f16ea00bd7f28c55467c6500c121d9e2adff31000bb188f5d7db3a4a00bd4925bb22eb98b00b5b3547bff978e200b542a6fb70d198800abd844fa3bc0ad1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨311,101327,0xb9b3beb6f39198900b9c076b4c92378a0000000000000000000b715a2facf2276300b73d742f72d132b0000000000000000000afb3e28f24cd88500b18d9f3514b3bb500c3287211cb012e300bd8d6b7ef11077400c16e447c89bf43300bbd9963e6db447f00bf8b32dc4622e4500b9c952b0c937e6a00bd65a7f3dc4624300b757f5bdcc05b2100b9ba60b2d28251200b315487e74e85e500b1a4dcf6a762f9700a91b5f5e29c12bd⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨366,101477,0xb711767381e8e3d000000000000000000000000000000000000b379589324614a0000000000000000000000000000000000000ad6958a98a4bac000bf6971b4ae7cf0c00b9e0a4b68bb740500bdbecedef4d3d7d00b91f03bc35bf37000bbe4c353efcea8f00b7176be51def13d00b9bb765850c3c3a00b3a40e97362bb7f00b715459edd8d60f00af2e944ac4e8c1100adf35e3bfe3364400a537b05e346af4d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨442,101673,0xbbbfa34b924487700b726c9ea0689fc500bb13f2e7c6b1a0f00b55efb493b3e10600b929b0183958b1100b35295fe092012400b70b5dea2de0ac000afe6442bc28b23400b33c4135cb1209400ab2575d9602b90000ab16d363052a26900a1304b9daa28e85⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,102770,0xaf7614eec4e785f00af82102009a144f00af89ee91c5a936900abb69e4cbcfce9500abfb612297faedf00ad11477ecb2d7c274a50cb4c5671d3ed00a71be15a42a13eb00a776b91755b89d600b9169957170573c00b36977b9f51e53f00b752dddc5c96d7d00b1a78d1b258ac1b00b565ca0c8676f1700af8f4aff2f4c7b500b3364b07c79c10100ad1db5c9e138c2500af57bba174e180300a7ae51cbf4f2bf400a7460f5354b260d009dbd80348c2d0bf⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨272,103648,0xabc70b479e2303f00abd443efb257e320000000000000000000a91b775d858a8da00a943fb98797b1300000000000000000000a1baa87e6380fe700a38c37f7c99ad2000b551f8c7902469c00afb1d673807e40500b3985431adb280d00adf99074138ec5b00b1aede30df837f800abdd793f5f78fa100af7d310dd178d5900a95ef4001ed13e600abcc3c6ed8382c600a5141d3a0d5cbce00a3b6d3f8dced537009b1e4cb328e2d23⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨337,103706,0xa91e0891344fbb4000000000000000000000000000000000000a582ac06466155e0000000000000000000000000000000000009f7386135e3178b00b19badec451238800ad066f4f81fe3fc00aff2085e3281bb800ab32b827db8822a00af08654c472358b00a9243e7c51b331e00abd96c50467fa2500a5ae2e7e551d2f500a921fafe631c52200a13148f6cfef52700a1097f07f54feed0097406e7662819ef⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103827,0xadfdaa0ae1b893f00a9421d753b3a67300ad33bbb5b26f4ba00a777aaa754905cc00ab45472f5d6dcce00a5633a5c14db9a800a91e8851f1ceb0c00a1f54592dc7988900a54dbe041092f77009d2fb8af209e971009d2bbb73aa3f7e6009327c2f932d8c06⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104503,0xa18e73a750abfc100a19a7c64b48c65900a1a2845301de22f009dd83294421bb85009f0e4856fdb4a53009f219b7d462664200971ade97eba7b3d00993c6d43957a7d500999419d3e1cada400ab38a86d6daba3a00a58a2c2b75e04c600a976266d051b72400a3c67b8063a32da00a78587f0d198d1b00a1a7d5d378ac81200a54e1306af0f22a009f2dc08845944a400a172a821c7811250099cbb530632f9f1009942527d98fba93008fb465bc2f6f45f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104760,0x9dd583780edbd04009de3157c710766900000000000000000009b21d14d47a6cb8009b4b1e11c7820fc000000000000000000093585ee830d17ea0095804057a34398e00a76b78be52c2a9f00a1c9071bfc793f200a5b1e5c0b2b86ba00a107289b57f80c500a3c4f9128dad403009dec644368c9b1c00a18c9f434889663009b662a9b55de4ed009dd874ccd29604800970fb940e1dde0500951d03a621c6eec00878b6cc2fe7420e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104563,0x9b106f6e73419d2000000000000000000000000000000000000975f9523bef32b50000000000000000000000000000000000008f796eec8d8633d00a399e0ddf6a10fc009f0197344a9be9d00a1ea672e0af301c009d298eabc898ac100a100c73accd7746009b16a3c8ee18b9f009dc2157090b43a400978b987a4596bcb009b04c87b9202f050091d25b84d63a88b008d1bcdee4cce6950081021a245a88ccc⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104891,0x9fcc7ca21b3889b009b20ff3da2d28f8009f11b0d9aabc2fa00994adae0e2afa3f009d19c7ea48b000000972d6e255837dca0099d7dc20b8d4e5a00938229a1e41dd4c0095daf8a4c6935ca008bbb20d4ecaa1800083de331d07d81cb00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106786,0x930b376822cd87f0093192739f0761530093210b565af2e13008dbf5a75731b5da008f21764d296d280008f41d97a1808c29008311c61d2d30baf00874ec8ca0868aa90087ca4f9253adec8009bf3e6e359fb25d00973760fa8de044e009b21c5c1719733d0095596f9e9c6331500991c052a9bdca9f0093266bcccb77a820095b030877cd6d63008f564f71337259d009151068fafdb8a8008909ab60fe32f270000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109437,0x8df8fe2d00654d0008f08c2bf0e56b4a0000000000000000000899aa4560a5a0fa008b0c33d9878162800000000000000000007d9c6faa2eba4dd0083593819e184d830097f8e8c273291c70093373abf8fdb45500971cd9a3b7e90aa00914ef17737c58f400950dd8b16814fb4008f10e573a3f73a1009190b91e6bd062c008b32f44fa07f07f008d543b0b2e0168d008511f3358a995d10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111322,0x89df417dc6f839c00000000000000000000000000000000000085abff4b37109db00000000000000000000000000000000000079a94a9399874010093e2fab80747f5f008f278734b05086200930bd738d2cc9ec008d38592247a3ba5008ff263cc7f190a40089f1fba7812d57b008d6ea0279a30de700870e65099b704520089437edd00d660a007f9cb39997b77b90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112589,0x8fbed418de3a038008b10110b37bd09a008de96674347514100891b7fa99d44c06008bbef3a8744bcff0085b7b565ae5bc9e00893d7fd201232b90081a8b27db87524200850008a75aea46e0075fc6d0e8a27db40000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 30377704488163365295366764326120032727580992401278765338958552538

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
