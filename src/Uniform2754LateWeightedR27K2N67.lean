import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,67,27⟩
def factors := Factors.ofNum 4263 5128 4421

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3421b108878dfe00d3421b108878dfe00d3421b108878dfe00d5421b108878dfe00d5421b108878dfe00d5421b108878dfe00d7421b108878dfe00d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨46,65538,0xd5d41a28a1c4c9c00d5d4d88c1630e350000000000000000000d72f00f58db9d1f00d731950192b08b10000000000000000000d7517e1741f3ac500d7654decbeb9ef500d9109f04cc2b8f000d508ec3c6fc6ace00d96be492a8b7a7300d561c2f7f74902800d9e53d8e906ba0c00d5d55a41f36706800db42bc070f04caa00d73337d9284e5f300dba5a51ee572c8400d7716dedead37f800dbc43ef9ff6134900d30b844a3e58d330000000000000000000d7203ad147cdc5c00d720b1ff096e70c0000000000000000000d774dbbce92a78500d7781615f5615b10000000000000000000d79dbdabeb0f2fa00d7b68b5eb1c566900d5745ec4244eeb800d5467300316eff700d5f0fe4e26dcdf800d5b3d180cdd32b300d74b38bec95870900d7210331212794400d7b8017c1e98d7300d77a2274dc3173300d91d8a92852bd7d00d7c5b970297b67800d91ede8f046d8b900d31f5c67914ee33⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨59,65538,0xd737f8938e97865000000000000000000000000000000000000d718c3f50b72004000000000000000000000000000000000000d51aff6726084f900db34c2f1d1745e600d71bdf69df6016600db4ff0d2fd213e600d732e8e1278a4f500db5fb028f7a1b7400d738ee06c76b57f00db563f405c523eb00d71d14f97e6150b00db1049b6c776c3500d545fc06b58c49600d7447ec92b28a6300cf8b69d99ee7665000000000000000000000000000000000000d780240717b47c4000000000000000000000000000000000000d75944a8cf10f7f000000000000000000000000000000000000d5585e7bec6d46400d7aaca61599ffbc00d75dd0f4ca31af500d7d0f91580788fc00d77a1f0d5f03b9f00d7e780be125c9a600d7815751d859ac300d7db81478033dc400d75eac16e0f594300d779934188206db00d58e2fc1af9a00800d3ac7c376cda09300cfd65084ad0652f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨167,68808,0xd7c7b845067f1c700d763422cd07f5e600d7a8e32d467465700d7458336105557b00d7720dd0d1e841000d70ceda81d15c0a00d7214bb01ed38c900d5776ff91df582f00d55e0408f49d5cf00d33ab6cbc2c35d600d11f83805bfdd6700cba1d9a8b95fb11⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨347,75731,0xd5080625e2ad05500d50cc83c76bf26c00d50fe83dde5fe3900d312380f1d049d000d32cc37963b75ab00d33be368b55679200cd0523564e66f8800cf3610c9d56bf9600cf977ccf8385c2900db116e59ffa8d6400d5cf1d7dec9dc9600d9ca59e4a99086500d57c7fbd97dc74000d9605590f2143ec00d5120947b1afd6400d7daf2c3aeaf7c000d3457c666802dfe00d5da3bfc681a5ba00cfd31c4fce8bc6b00cfc6385d8f308f500c72fdbdc8cc856900d5062c061d5cb0100d50aee1cb16ed1a00d50e0e1e190f8e600d30fc1ddc4d987600d32a4d480b8c45100d3396d375d2b63700cbf6e472007537100cf31383b2e55cae00cf92a440dc6f94000d7801715355b74b00d5cc36f6c5ad87a00d7431f740a8720700d57a15221a7826f00d5f2336d46e317900d5102f27ec5f81100d5514499dee295000d34306350fd7ca500d351d432e2ed05900cfce43c1277598300cd2e39d8e24e7a400c71ed299861f353⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨507,80667,0xd1cc20f291682b000d1d40ca6d68f1960000000000000000000cfba8c33801a06100cfe23d39e512bbf0000000000000000000c9a89cee80b5b5a00cba535849acbfa300d91a1181e0553fc00d3d2b5a373d87d500d7baeb6b792a50800d366140ac13a12c00d73be2ece26706f00d1d9868343feb3100d587d43291f6c7f00cffc66172eea05b00d35f461e17efb8f00cd26c9ffe768ee500cbac1bb886bfa3100c37cf860f455a120000000000000000000d1c4c2c3796c3c100d1cca380f04f2250000000000000000000cfb0e3844fd027800cfd86204daf51ac0000000000000000000c98425e30684e0700cb917be202e548900d58df358fd3181800d3cc821bdbee8cb00d539bfd8712f0dc00d36112efe4ddc5700d3c0d1e0a41d32c00d1d215e51bb639100d317a3ccaa1a0eb00cff26ad2c9276af00cff7598f370018600cd1c784104c6e2900c928906d6f0cf1800c33839196cb504b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨484,84206,0xcf686ee75b92dab000000000000000000000000000000000000cd4a3731b381987000000000000000000000000000000000000c77287d1897372300d5f09773ebea12700d1943f91fc17a9b00d574aea4c13840900d1278608ad0afa800d3f688ecf8ac7fd00cf6da18e3b2bd6900d321ed4c2919ef300cd63b883d6fffe900cfd0110c776fa3400c94320447e8df1a00c90c475bd2bede300bf91ff11116700a000000000000000000000000000000000000cf5deae35d82d37000000000000000000000000000000000000cd3cd77e01ade48000000000000000000000000000000000000c7453789e2e6e1400d35f5543fee9e2e00d18b19fe5d9fb4200d308e61694964a700d1203df598cf38500d1665dea250417c00cf630c8106b921000cf9fc579afe6a4800cd5607c7a3dcd0700cd4ea9d5fb1a67d00c929e8a0d69712300c57623d7fe5a65800bf3e78b4728860c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨420,87285,0xd1142b8a60e592d00cf2d866c6669fc100cf90fc0486d003100cda4c8d3a3297e200cf01b2df2e5b66c00cbe42c49b5fb52d00cd162fdb577575300c99f8d13684f6f200c98c268561d6bdf00c507ec76130474500c1b83cc35da362e00bb145c2ffce5581⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨285,90355,0xc91adf98706522c00c923709db97ccc900c92910ede9a8afa00c5705a08bbae6df00c5ab1cfab5acdf700c5cc983e8a0d7d284bdbde10b8e4e7de00bffbb3b58993d5200c14f8ce976f518100d108355d53725bc00cba21a28440781b00cf6d88a65e6975d00cb1714ccf76dbde00cdb83368d3a0f9400c92ce63481e7b1c00cbafcb5003c220600c5e1d742fdd12e400c904e039a3acb3300c1818d19e661e0500bfeae9470b79eda00b7a1a5d8370d46300c91b930e804b4d000c9242413c962f6900c929c463f98ed9b00c571a5e650c54f900c5ac68d84ac3c1200c5cde41c1f245ee84bdc5bf8fed3cafb00bffe5011fa366b500c150db17af4663200cf51ed219ca4c0c00cba2fb1a70e958f00cdd660b89d2dabe00cb17acdf12e43b400cd1caaf22da86a100c92d99aa91cddbe00cb1a086cb0d715200c5e3232092e80ff00c75c673a45b646700c182db481eb32b600bf44a81cfc9f5df00b7a5ae44c146374⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨379,92655,0xc55ab39dafe253f00c56482d585bb3070000000000000000000c1d7fac26eda49d00c30e5ab9fe865d10000000000000000000bb87d56e03551ec00bd66ab1fe54d3cd00cd52ad177089be100c9093e145be32fc00cbc93d1f3a81ed600c759517d569cf9600cb0d1953e26968100c56b566ffdc4c7000c9075b1d5a52f8700c3253cdbd00644600c55a05aee04cb4600bdf2b38310b095a00bd65273682ce79000b523f9bf8d726660000000000000000000c563bb5dc58efbf00c56d8ebc038b37f0000000000000000000c1e80c42da57b0f00c31670c7bfcdd050000000000000000000bba00254ad0ee8100bd7820da6a8716400cf7d5765a47718500c90f54dbe61c4ef00cf016b8934d065c00c7614d886aaa3de00cd2effc4b3af2f600c574652a4b1a48600cb288857ccf3ec500c32d5b5a9ab7c9e00c7859ce6280e5e100bf02341e48d688f00bf92256720c8fbc00b51e886e6dae554⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨801,93501,0xc1b1c80a4e45fd2000000000000000000000000000000000000bf410a9f12ec2c0000000000000000000000000000000000000b9527aac2410ec800c9a14aff53487fc00c54595285066f4200c917adc44d0cabc00c3a55761770110300c7484f2aa490f5900c1bb23f0128014600c5438df09f815e000bf65b8177828e1400c1b25195e79b32f00bb1785222d7890c00b9c2157b3d7237300b135252e2d88b2d000000000000000000000000000000000000c1c95c1ae6f2184000000000000000000000000000000000000bf5837d3156daa1000000000000000000000000000000000000b987f63cf58be3e00cbd5dcb1fd8661c00c55478abda1a34700cb3ae96847c184800c3b9746c593edd600c971ab23c3cc38700c1d2de128e0dc3b00c76c50922f996a200bf7d577ab7f782900c3e9085d0a0880200bb366e6de4975af00bbfac8b003efdac00b193f471a9e1845⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨887,93722,0xc91eb782c90cf0800c1aa4da717dd27400c77f5f70ba3d62500c1147cd97c9e34200c5c01a96ff9be6400bf24262d338da7200c3b3fe27ff2f05500bbd2f5db258a0eb00c1188bf0dca6e4d00b756e5d09cb606a00b9146f675c98e0e00adbe7afc8f0b4f7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨534,98851,0xbb7ec4ebbbb5c3b00bb8a6c895fdf61c00bb92141712b170000b7eab768f95390600b9191eef64f44b700b92d7f75d94382600b16b8df52c10bfe00b369fdff6484f9a00b3d877621baf1e000c3e7343126f36bc00bf4e49dad491b7400c334c5d7f45658500bd9902114bdd33400c15633e298e0b8c00bb974b1eed7bab600bf3b9b3f7c413b400b93a6dae20ecf4f00bb82694ba3f30f300b50e09e9ce1232d00b3ae13c0f83e7fc00ab4d55cc9214ec6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨325,99771,0xb7eb8a427c35f7100b7f8d67656f58a50000000000000000000b54de14fc3b2cae00b579682ebf046450000000000000000000af20ee18418ebba00b10123ee061a73400c13982f5778711100bba712e02ccae4200bf8a78b32aff76000bb015d0bd236caa00bdb507cf74871b400b9010bd85dffcef00bb9a9ade7b5224e00b59656933e5212900b90da2de50f14e800b161951b2ce02a000b120e6730c79a8500a7a033ffba5723f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨378,99888,0xb54459a1ec1cba8000000000000000000000000000000000000b1d79ad808c613b000000000000000000000000000000000000abeff40e26e786e00bd93e380f52a01900b90e40db912b17300bbfc63edb8304dc00b7496069e5c212a00bb1ac574557294500b54add08270cfae00b90b5a0f15f180d00b303eb94a94846500b55ee25b619826700ad9256abdaeb21f00ad6ccbf9179f08300a3dbebfd07c79e6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨455,100208,0xbb07bbb7bf0d5be00b55d483d9b632cc00b94a8afab01226900b3a788b4262be2a00b76ca3da7c0091a00b1a43301285095a00b55154afd91d8bf00af3ae3f0a1b586500b1a199b420d198900a99d4f706ac18fb00a9a81cdb811df38009feb3236b5fc636⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨320,101439,0xade6b38738c213e00adf5920ac0c492500adff560d27cbec300ab2aae957160aa300ab57359cefb3fdf00ab70949fd87bb8b84a39374164fb105a00a59e25e4db79c3f00a70f0bab01d29cc00b758b34e60b7d5f00b1c14a7f57ab5b400b5a98f34f9457c000b10bab2eecb979300b3cac520f7a9cf700af02fea540bff7900b1997c5986d464d00ab80ae202e6a0ae00addcd2c06a51aaf00a736325b887be6600a5f989af1f732b6009d6f1ea15a7213d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨294,102431,0xab348f000c2ec6300ab3d05b3db529870000000000000000000a792121bcb8feb100a7c7b828e5f4c0c0000000000000000000a152c3ac112a68e00a32a703d2fa7ec000b3b5e05d0dca49300af1a0a593c0db1b00b30c22b6c59471a00ad4dbd861aa76c200b1206843056d83100ab42e9bca6f5a6b00af05ecb33efeaa500a7eb650decca03100ab49e88da73affe00a399a6bff9df35900a35e91b11547b8c0099e3230a6c8bd39⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨354,102590,0xa79334fc0bb976e000000000000000000000000000000000000a51b617aa9c81970000000000000000000000000000000000009f26aa0a481817600b116b489f2b823500ab6442a34310b4600af5567074b6dfde00a9a6463c20c99ff00ad70eb1ee5fdb0f00a79b6e2f6d7664b00ab52377e758919800a538ddd8ecc104f00a7ae0c317693d15009fd83498133f584009fbfa69f0dac5f0009719b6547c0d242⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102809,0xad67df79aac226a00a7c7b37382a135800abb793f4ff961b400a70d300944bd6b300a9d84ce84cca79400a503f8ae8179a0500a7a9ad48646989200a17bb40ab9fcce100a5019d22019e7e8009beebf2be41d82f009d07752d012293c009311a009f648bfd⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103530,0xa12fef05816bddc00a138bda45e8155000a13e9e43320ba2a009d765dc89851391009daa2745d561140009dc76e01624fe500095f0266b6eb387400990a90693c77405009951f8f01c60eed00a9cb6c207c7356a00a5221060da74fda00a915f29b9e3976700a352b442e4532e800a7261decbea6e2a00a14282ab53c050100a5024592cb09583009dd9d414998979900a12b13db0168be500997f43472fcfe080099282afcecefa39008f9b7b13b522ee2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103809,0x9d83bdf56f8f9e9009d8df2fa35ef805000000000000000000099fe4647efa6f51009b1f0eafccdd977000000000000000000093ac5b2474238110095856cd48baacb600a71da40f6e21a6500a1684887c35330f00a559714d1e981a6009fa5262a315f17300a36fec348dec33b009d94f189f65616a00a14bdbb409c72c9009b33f240558e3e3009da2b63da96d37700970457ffdfcfac20095a1bfdac1dd4dc008d15ed7408a64e3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103264,0x99e9cd1a271a2cc0000000000000000000000000000000000009755dc6b1d0cc6b0000000000000000000000000000000000009131b31e13ee9c800a35b5ac3f4db5c8009db65ffb247e5b200a1a62c778db3728009d01d564324987b009fc535931379aee0099f3a5a33a5ae82009d9cdbb333b8dc20097795ee18492679009b03bd86f71d29b00931213d3174d64e009171809e8affb32008527f1dbcdf975d⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103191,0x9f9a56f519d8926009b02b5e6dce2b2b009df1dfedaedb5d700992f62241b69ee5009d08cb7b4326935009720cf9163943f70099d46706cb5a584009396036a3c6f7c700970a4cbc1954691008d7f6387423eeae0089a2e669a521636007da1eac6ae8b5e7⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104512,0x93195de20af422e009326b855c000ece00932e47dfa1c4ecd008f1581927faba9e008f5aac5c50f44d4008f7cb9be98052e50083f6e3bd69828840089254bbc4c0faee0089902b5ac0f9fd9009bd9da8650e249200972927f8d646ae6009b1a0902bef7775009554286005b97b20099209f6813d14bb0093336eb5d6344010095da148d1e4b3cf008f923cf7baa38ed0091c63a6b7bda7a90089cf5a2f90493a10081856f1a5ee26c800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106507,0x8f263d5df81c787008f32a6e14126ec100000000000000000008b241499d1a5643008b69bbf30abd19a00000000000000000007f7acc3ae71316000852e70009c1c9c90099023011a71f36a009341430f8db78ea00972d18af3d1e7460091678867bc2161d00952cc1bbba88cdf008f3ae5bf74167f50091e799573bf8f4f008b94b6d7fe4f0f7008df187085dca4930085de64adb07b9be0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107816,0x8b34605a2a57969000000000000000000000000000000000000874941fa4450fad0000000000000000000000000000000000007b869abbf0cf0a800950e0bcfecdad15008f4e48822c704bf00933720eb064b1fd008d716e164b2708d009132dc3d59f2013008b3e8a85d92db78008deca81f902282200878b247cbb4bae70089f4b6655e313b00081698e9e0d3c2d90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108884,0x9112e4bb7883483008b52db7ca65cb23008f38ed563db6f3700897131241c8fc63008d2e4189a61a1cb008734727717c1c360089cf97a2f1939830083531ba4a215a6000859a7d5b04cf6c50077d2f568b70ebc20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 11600229737119379812837919200651551879452541641889845088388919081

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
