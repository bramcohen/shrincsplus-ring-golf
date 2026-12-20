import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,40,30⟩
def factors := Factors.ofNum 5109 9152 5740

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d51f6ed0d9a1c7600d51f6ed0d9a1c760000000000000000000d71f6ed0d9a1c7600d71f6ed0d9a1c760000000000000000000d91f6ed0d9a1c7600d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨396,65538,0xd5c58233dd85a33000000000000000000000000000000000000d726dbf20018a08000000000000000000000000000000000000d754ece8a65f99c00d907d8ce72491ca00d50073a1ec3102900d9602a24c218fa900d5566d7a10b56f900d9d561a2e23efea00d5c603e9babbc6500db37ab2dbd9e4df00d7287ec995b674a00db94d3632a6bfcd00d7610ce9d27929e00dba5540fc544dea00d123e7573366b8f000000000000000000000000000000000000d7f5b5ea7154512000000000000000000000000000000000000d94607388ebdf0d000000000000000000000000000000000000d9783eef8d79b4300d7419756a6cb35100d71bdfcb282ae0700d7ad33705377db800d77af2cce5797ee00d91de74661d0a9d00d7f646d39e76cc700d97b27bc5e0ccaf00d947db2567e443c00d9e91c3df7665a000d985cab0dcbe43300d9da4c54539384800d313704c766bab6⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨618,65538,0xd95dbdccc088e9100d9211c0aa4e657700d97b54653058b7c00d936e5e9f6295b800d98a607df791f6000d9397dc4499d01300d979e97795a54d400d9163638968834500d91c379524834b200d716e52a9580a7f00d368951d415e1ba00cf344dd97c1372f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨450,69568,0xd781b1c66576d2100d7873db50b5307c00d78ae2472fb33b500d5ba2a4d27d4b4800d5e18190e8d814500d5f7ec0906b277d00cf6b8497a5e56d700d1f3e4c627f99ef00d35047e2ac1821d00dd3cd09c66989e000d91498ec577e1bc00dd21ca89900893300d7f1978ae99cc5e00dbe9cd92a16829900d78d5da1e23371500db6a87d9bdb3eeb00d70312bb2441cd200d987ee5c4dd5dc000d3851e2fb893e3d00d339584053ef6ee00c95efeec190969a00d78248b9a4364f100d787d4a84a1284c00d78b793a6e72b8500d5bb09495041a2200d5e2608d114501f00d5f8cb052f1f65700cf6f47cb34f342e00d1f5c65fef8089b00d35138af8fdb97200db8ad6f291c308700d914f8d0960bdaa00db6a55ea1f547a400d7f248ab0f2866e00db332e93ede411b00d78df49520f2ee500d9c8d9d6fa380d900d7038239387843f00d7ef99f66f1235200d3860efc9c5759400d170b15a2bf37db00c965158315ffcfe⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨587,77226,0xd5624d55ebd33ed00d567d1d4e5332cf0000000000000000000d35ede494c4be1a00d37db6da2bbe2bc0000000000000000000cd05f6eff563cca00cf347608e1088ff00db86a89eceeab6000d748953c0da5b7d00db3ff9e10dd749100d70722631b9196100d9dc23ae2924d6f00d56ba00bb5d6b9100d931d69bf9d00eb00d3920247507cf6600d7161f7f7a60e2600cfc4fca5ad4611600cde11fa858b04a800c59577ebdaa1adf0000000000000000000d56365ef71a6a4600d568ec2d3aaa5f80000000000000000000d36015f69b29c1600d37ef777b60a7b20000000000000000000cd08016af58484600cf35c5720d9411400d9ea5b3d7f463c500d749849c33df15300d9934f9678ca64300d707e6dc43998e600d92d0e8c88df97a00d56cbb94741cb4400d784b1c01ec39c200d3934890e27c1ae00d56301d5f22690100cfc6797377188d100cd2b730f7b21c9200c56ec862fcf073b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨545,82602,0xd3130d817ff6378000000000000000000000000000000000000cff260c95f143ad000000000000000000000000000000000000c9ab68179f48e5900d96e51dd45852f800d52c643626f99cb00d9176ad0c83fbf300d3be1ec419ecbbf00d77da1c0b5e789e00d316f08d3bccba800d5b98c764765e4800d10d2fd5e72f2cb00d3580ebb672524b00cbb6a3ca058ad1700cb16eef91cef2f800c17800d642b8111000000000000000000000000000000000000d31434e4eab1fb7000000000000000000000000000000000000cff4318299aa9a6000000000000000000000000000000000000c9a7fb135a32be800d7cdf64b563697f00d52dacc591f236b00d76210d938b639000d3c0057692f057f00d5e55947f386d8600d3181a7f42a9ea300d51a77a46e01a1600d10e235581ccdc500d1bb2ab2f170e3d00cbb572363e8875e00c96981d2ff224e900c1584fb855181d3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨613,86802,0xd56c77455c02acc00d1d1b845b7d6a4900d508cb1f5217be800d145e009c6136b200d352622235bf72a00cf756d0fca32cfc00d165ec889356b4700cd3893a7b73a34800cddc86ba32fb6be00c74b3e600c5050900c563beeb9bd8c8f00bd1057e86a0fc14⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨493,90660,0xcb9bf269a1041ab00cba929373cdf0c400cbb1d6f1b2991ce00c7f1d6cc3b002de00c9251eace73f81800c93e4df730f21e24ebfccdaa39057a5f00c32736657bf5cf200c38dc0557c7f6aa00d38decaae23969400cf3a82cb17f032100d3119f8f6f1025c00cda08d3ef2db8da00d144ff78ffd13d600cbb7c097c09666500cf351fd89d331cc00c94e492f4c06e1a00cb549fca3da1be300c3cc81839f9355e00c1d95b3ced0c10f00b95e958f8e9b8c000cb9f835584db63000cbacba2320b654900cbb567dd967065300c7f841d80c9cb9d00c9285432d00dc7800c941837d19c06414ebfeeb0b317f34cf00c32cdb85c43011200c3936575c4b9ac900d36d9699a06ca4e00cf3cbedbb2bc26c00d1fa01c2a91e45300cda396487e69a1200d12e2c661e1611400cbbb5183a46dae900cf22aa4904c1a5200c9517eb534d527800cb497bac22e64de00c3d226a3e7cd97e00c1c3b7d4180ec8700b96c64873ef6222⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨554,93658,0xc7d523d17d7a74600c7e3b509af89f620000000000000000000c522a60cda3df0b00c55416ecea2bd0f0000000000000000000bd62012028d124a00bf7da5aada8486c00cfe7285fbe295ff00cb7bef1d32b20bf00cf44274f854ffd400c9e623025925a1a00cd74185ff854e2e00c7edda62163be1300cb5caa9f4680b0000c5751536a3dc63e00c7a2c86e827481100c1147ea7c0ac33600bf2530066b7b49600b5a50f2e10706890000000000000000000c7dd87772c7a38d00c7ec2dcbd8d2df40000000000000000000c529c007ae5b8e600c55b72c463bb16e0000000000000000000bd7f493de8bf66100bf8c1ddcf69488100cfc09a4f04cf40100cb819dc7f08a19000cf2c77fbe1fd4d600c9edb6ff1b4bab700cd5a98ce654c61600c7f66186485640d00cb47a9bc7f858f600c57c9ad946c553a00c78fea8f2ceb62900c11c42f677e6ed900bf182b16630e33e00b5b66f6f90d7673⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨617,95072,0xc50eec01f9ce4e6000000000000000000000000000000000000c16d750ed275d75000000000000000000000000000000000000bb1f590eb6c509d00cd1971340ffdb9200c7b441b02a1434800cb71910238fbe9100c71393afd727d2e00c9a4033722c506000c51582ca348f43900c789df0017c141400c19fbd52feca1a500c3e39ef3473196f00bd13ce24993b18100bb4df5c7f0b8e3800b1ae085ff222862000000000000000000000000000000000000c51c7c3b8642c3e000000000000000000000000000000000000c185802abfee2aa000000000000000000000000000000000000bb518074c91e2d200cfc7251231dc51600c7c6c1efa9af3bd00cf2ad440cc13b1b00c71fb949c7a34cb00cd539e99951d4fd00c5232820317684600cb3e7b51133543c00c1b8543494bdf9c00c7870d86b69118f00bd2e2a5e8126eb700bf0e09bcaba57fd00b1faaae3c7a0fb3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1415,95665,0xcd013b667bad6f000c50823d4b09036700cb4f9841a31e4ed00c34ce2d0ec4348a00c979f0bd82a40ff00c14e9992849640300c75bb11737bf51400bde8f3557991d2800c393a243857a5cd00b91d657fc56a3fe00bb1051d6b84c54700af08f6b4cee0134⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨812,112767,0xbf2d6f7168325e100bf38ec72c68963700bf4078043b8622200bb2dc42f1962c4200bb638cf564ff13400bb823237eef8a274eb3232bb0ae43e8b00b543b0c6e5d441200b5b1e2eb52d8e6200c92a41639d269d100c371d0bfa11914000c749f03570a219400c1880b46452169000c537cff92e6420900bf459bfb232bd2b00c1de54c71840af300bb95a48a037ad5400bdc409e5d4616aa00b5f553c2d7222d700b535cc7c4bbde5e00ab59f9bae68feb6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨293,110653,0xbb446452624330300bb4fbec61986a210000000000000000000b75d43b7b467bdc00b79955de9ff8b640000000000000000000af8f0016b1f9c2100b197a25b185356200c52e9c0a20357e200bf730be0e4c118b00c355201f39ce53500bd917d4fc8825d300c14ae85aef5088000bb57ac2c98ec2ec00bf099348b57b92100b7c16ce646284f700bb187756e206c2a00b3287dfa2a0663f00b1586c14bb9789300a77328e9d3d6559⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨325,109271,0xb76e6277a1c954d000000000000000000000000000000000000b3b2f3fbedc52af000000000000000000000000000000000000ad2fe50d023fc2d00c13ebc7dce462bb00bb862e2aa2e986200bf6c7365f02883b00b9ad21d61606a2e00bd68b89460b342a00b77801636cad46700bb28b139478278d00b3efd95ff80db3c00b741cd4002a0cd800af202ae38b9ce5c00ad791bf14cd33f800a36a0a131164eb3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨367,108662,0xbd5c7bed5664afd00b7a84b345d7a03500bb9059e25df538c00b5d4bb0ebc1e87900b98cf25866b5eb700b399d7e4a8c6c1400b741f3c6745f65400b1009a11973836900b348793b0c9454200a9cd9dc44fae1fa00a9725c5303b5796009f31bd58baf79c1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨324,109440,0xaf92159e16dde5400afa09651a6d374300afaa1cb70d791ca00ab910bc35f3310b00abd99dbb26c9da700ad017b9a13224e54ea33bf24efddac3600a5949383d17125800a711bc854780f3800b9821859beb7a8d00b3d0940ffcf106900b7b6d5bdadfd21200b1fa3e45fef432a00b5aa24231de691b00afb099fa5cdd8ed00b34be7af4fc9e8200ad0e9a2ebaba71600af336877896c88e00a73d769eb228ef600a5664f4f9fff162009b848daf43f9c49⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,110347,0xabb55a695fdb8fe00abc42f19117de730000000000000000000a7cb7cc64daced800a90e064cb1be3b300000000000000000009fdf7f95e83084d00a3003a5bd90685f00b5a3c26f16fd1ad00aff36edbf62250700b3d9da2395315ba00af0e88664572ac100b1cb8d98803c14600abce87eece8996000af6d39fa1484d7d00a928ea4c23a91e200ab7686d394af69100a376f97ac4c4f1300a1aff7f8eb50d850097cb59543a50f4d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨303,110486,0xa7ed54ff40ff761000000000000000000000000000000000000a51c9afd6e22b2d0000000000000000000000000000000000009d791f5f4b93a1c00b1c98f7c909bdb800ad0e36bcf1f631600b1026eee3219cfe00ab256dec5319d0600adf84e517a15fde00a7fa1d28905160c00ab9675cc6121e1300a545367e82a614c00a7ac2614b54c236009f6d00c6d15abe5009def0d95d7510240093c42685ecd39da⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨337,110591,0xadf969fa288b5ac00a9283354bd6687a00ad1d0f7fab8d9c000a7411f93a0b7f8b00ab150ffea1c699e00a512e9c5ab7aab200a7b73c93863878e00a14f51b5b93626500a3b466955bbff4c009b22a56dffa01860099eae85bfd02e13008f842a713bcd2f5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,111636,0xa10ce1345dcd78b00a1169b98b2aab2a00a11cff36f3d550c009d05c75e8b85f3d009d3531eba931388009d50364d2b2cc064e939d835dd4823f9009702a8d85b2017d00975ca192a146edc00ab1804819b0497100a5444cb6b6b8fb400a937e8405892ad600a35a3043f86ca9a00a728813e7122e7500a121598ce51bbc800a3c361645ad9a91009d615b30516a3b6009f9771e35945166009793b1cb34f6db10095e075c9d7b0655008bfad2eb4b4bd12⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,112587,0x9d24091887ae8d7009d2df6ea4b5df840000000000000000000992c6e4061bbb750099610c3b5003d9e0000000000000000000913de306b9b655d00934ba79878a3e3300a72f6e6d47a4dd000a15bb8c9f6bbd8600a54faf77fc602be009f7116ecb076e7c00a33edba840c2c82009d34e458e4e41d2009ff022a2be65def0099842ca8a59605e009bf21ce4b9a67220093e1ed5a876d9730093252a04d849d9000892f4540e3c1688⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨271,112653,0x99498ce251b47cc0000000000000000000000000000000000009575babfc95ec450000000000000000000000000000000000008df6f4567d1998b00a349935a36e0b3f009d7751b0bfc10ac00a16d286ffdc5e3d009b8fb8fce04f872009f5d6df39d20ebc0099521874c1eb1ef009d1459633022e700095aaca2e101ad6100991e63141b653e9008fdc4e39704a0c5008f526fe2d03aff600852d6b6a3a1535c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112632,0x9f6b29cf5fcf74800999aebebc96b34d009d925477f1c38a60097b59216083e3f7009b803c4d84ccc140095704529f71356000992bb9d92b23ba80091bb33d962848d5009526a8ffaac0943008b84de969776f11008b4567a42f62a25007fea0a18fba6772⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113276,0x916e739568bbb3600917aed6ed0fcc1900918340d8e8927cd008d6ae0b5d579cd4008da7534cf50301f008dc97f6803cc9ec00852c5f19f97d41c0087763c97d4dc39c0087e67d78fda9a9a009b8e89a1d9a59e20095c1e44e748c2a60099b5b2330d50bac0093d99e74e582d7600979b4e8445c9b0d009188c456310cf700095367fba7a0cabe008ddef92a583ba6900911a5612277bf77008916d7da6ae8ab2008735cb7a2d8accc007d5cbe88ed5f268⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113582,0x8d8610714145348008d931711f58e136000000000000000000089917922647dff60089d656bc62ddd4f0000000000000000000814a501873a23e00083abda27b748e990097a23443d5734fd0091d6ca75e4998830095ca283493b37ae008fef00a1955cb6a0093afdfdcb81bf29008d9c0c8e6fd222d00914de252870c015008b01c6aa21d094b008d4d8a77d9758ba0085390a98ade3abe0081e8da416f7114d00739cb6bf531b20b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113310,0x89a12d1cad2aa2800000000000000000000000000000000000085ca68d9d5403800000000000000000000000000000000000007d5c162541df8b70093ae4c11dff2d2d008de44c4a029b5f20091d8ee3f7a9d47b008bff81427cf6cfd008fc08c81d4a6c9c0089ac309464dff61008d5decca359f6df008707f09375913a100895d38a883f5a7a007ffd4090a09fc4c00794ee7550054262006b96f511394cfc9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113359,0x8fbba596e1224290089f334ff3da083f008de65117e875f930089067dc0e1dac94008bc8801ec01869e0085af297a0ffccc6008957d51225a85ed0081e2f041ddef9c400852f3b3f8f4f5a900799664f8206b266006f9f6392a4723f000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114927,0x8165d4925d4a1e3008179c3ef824d1ad0081850d7a0c12557007d05f400d0a9a2c007d583999ff58c87007d80ba9f0efe615006ff6286c3e7529e0075330826af85e960075a45182ef8f766008bbf53cffe9cd9c0085f466d8dc46de90089e07f45f1b1edc0085004712a1e82ec0087afe0d3085981a00818cbe59fa722ed0085292b70762d22e007d9a5144bb5ac1d007f8ee4185f9788b0075e74aee02f34e50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117330,0x7d4186b26cc759a007d526ea3dd0d8ee000000000000000000077c22370090904100792e390ab643d8f00000000000000000006b7a3f228b19ce000713c9a053082f930087a90a8f707fd4d0081d73e6615fd82f0085be2e885d2fdef007fd64f9c8080b080083856fbaa517140007d5da2a94378670008106a18f9ab8ddf00795dbf39ee8329a007b820da6e8cd1bc0071f67b22fef1c3e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119116,0x79231285b7d422500000000000000000000000000000000000073c0d6905abb6ae0000000000000000000000000000000000006786093dc12eb570083819bf8905c8da007da8b7ff777b00c00818e9f639cd739e007ba100e47145c09007f5634c81bfda8d00792f8209924ea09007bc9e4cbe288d8000752432562d9ea7500776343edb33754e006d7a7d7043a35cf0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120379,0x7f5373c4fc927f800797426e52951ecf007d5ad020860b0500077688bea0fd926a007b249baf8b4c7790073ff1da2148f20300777b571c408bf74006fb383659bac28b007313674d002872c0063d24779c1365490000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 28427732369437358975604800890813607320330873631926751880599893

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
