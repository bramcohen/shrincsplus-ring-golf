import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,67,29⟩
def factors := Factors.ofNum 4263 5128 4421

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d3421b108878dfe000000000000000000000000000000000000d5421b108878dfe000000000000000000000000000000000000d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨46,65538,0xd5745ec408ebcbf00d5467300185132a00d5f0fe4e01d174800d5b3d180abd3b4f00d74b38beb04074c00d72103310a212bb00d7b8017bfc9960e00d77a2274bd0370700d91d8a926e256f500d7c5b96fff44fd400d91ede8ee53f88c00d31f5c66acc36dd⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨39,65538,0xd77b1a82f1a952d00d77da90a4e8be1100d77f56ea80f4a1600d74181bf93157b200d74edfdd94cdc6800d7567dbdc2c267100d321341791748ed00d511fdfe2ac7e1600d558380d688fdac00db7d7180f2f4ee000d75e9c4a887a70500db9e676d9f39b0c00d77a6cb6718530a00dbb080a4d1851e300d7807bc99a6e40200dba1e2647ab27c400d75b530ffcf60ba00db4561aea02a8b200d58332c64184ed300d733940e2db084700cdf23c08c8c897800d7765f10ce765fe00d778ed982b58ee100d77a9b785dc1ae700d73cf05bd2ff8cf00d74a4e79d4b7d8700d751ec5a02ac78f00d312d6458235b5600d50acf15232874a00d551092460f06e100d907a3f0542acc400d75a7df4c8d33bf00d91ecf629d37d0c00d775ea783976e7200d92bcee44f850fc00d77bc057773b4d200d9226583799a6eb00d756c1ac3ce01d800d7c3bf635058ebb00d57c03dd39e580800d3944efaba5364c00cdd256879e1201f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨46,69044,0xd70885d0de0b02600d70af54fab9610b0000000000000000000d553d1cd549e05500d5652a73d0d04180000000000000000000d11ff1c1942df9300d1c614c23e43eb400db9a6c6935ded4000d7678584fb3c87a00db7bee88ff5eaa000d747ce079695d0b00db47ad3219a59b000d70ca0d5b5fdec600d9f7564f598f00100d5706b09a94c92300d9255eb69058ee800d3247bb06b5e61000d365aeaea3718a800cb689eea45cec420000000000000000000d7004156d88d72900d702a9d4b6f5a760000000000000000000d54494ff7b1f18500d555bec5e5fcea50000000000000000000cfdd2ed17d73d4c00d19283ff02d8f9200d91e71b33aa7e2300d75e831589d070100d909f32cbc0a76100d73f086e642df1500d7cc0b5728e6b3600d70450953dc73f600d762c11a8418d0900d560e19cee6f07700d59e277bb854b6c00d30a05fb775111a00cfec1a97f42ac5500c9c8a71937b2017⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨43,76452,0xd511115f9d6c10e000000000000000000000000000000000000d3340b53d9e48da000000000000000000000000000000000000cf236184ba47da600db16b1c17c9575600d5d787b39ff403900d9d0f5e56e6b09400d5815309959bd3200d963884b4ca155900d513a2a7d1620d500d7dcb44aeae702900d342ea3cec37f4400d5d83204438849000cf9c3ebd40833c400d10675bd64b0bd900c7cc77dcb77d7ec000000000000000000000000000000000000d3fc96bdea0dfe1000000000000000000000000000000000000d31483cde91c3a8000000000000000000000000000000000000cdaabe88d76f71c00d787a1dad88f93300d5c11d423d9b3b100d747f34c4840b4800d56c5baaa58e18e00d5f715e7273ecb500d500ca96e9559d600d552d21bc4d0c8900d322eeaa12e9fad00d3507a890f813aa00cf48561b82d3ef300cd6c6d0029096a800c70dcf6b1309597⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨165,81912,0xd58fe4193f5baef00d3adc1f6ce9671000d539988bb6ca35c00d342836c614d95000d3bd3f7376f541b00d199b33216e497100d31246c1d863e5200cf947c4e71ac47500cfe554d40b3723300cb647753e538f5d00c9cc43d3c252b1200c321cd30da1cf42⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨371,86104,0xcf11e71f35663a600cf1926d2c5782d900cf1de9984dea7a500cb9cd10e89e54ba00cbd6036e4a02cc000cbf69a74ad9790000c519a0683cf6f1000c7581f81e10871600c7c6783d7f727f900d5b000866d1e3e600d15c76874a06ed600d53b0dce8e41ac900cfecf7edc8a392d00d396bfd5ad2869600cf2127ef959789500d1b6bb97309be8b00cd05a451f3843d500cf3a006c476711e00c905005994d9a6e00c789adef2d0f59200bf3e6913f24ec8800cf12925cdb1adb100cf19d2106b2cce400cf1e94d5f39f1b000cb9e33917f6bf9d00cbd765f13f897a400cbf7fcf7a31e3e300c51d36d4e40339600c759eab8348e95800c7c84373d2f8a3b00d51355352d091d900d15d3231dc519e200d393bf07cd91e5700cfee04eab0a67a300d305be64bc8b18b00cf21d32d3b4c2a000d11c8bf8f533c4700cd0655936e4794600cd9ce18f58f3d6100c905e5f4be9cb8f00c5e8a651c9979b300bf424c64fcbdcbe⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨428,88972,0xcb74d39a77d7aa900cb7ded083ed297a0000000000000000000c91f366470eee8c00c942d66cbe996940000000000000000000c1ea2200e70dbab00c3df80d6042088900d33a941eb6424ab00cdf4ecb73ee377000d1bc40cd44d246200cd56c194409b9ef00d115b0edf07720c00cb843f2273210aa00cf264bb0b93655900c95a7dfb3fed2a600cbb2bf24d0a8b2400c54e7001ebed8e900c3dfee94003364800bb994e6790d55780000000000000000000cb7668d61166f2100cb7f8639966cb210000000000000000000c9206ade1e3188700c944191c5b09aff0000000000000000000c1eb5974d053acd00c3e0aa01ef2bd3d00d191e9d8f4d66c100cdf70a4ab9b41f900d11d5632be5497c00cd5830de504678100cf660556ba0926800cb85db0672a297b00cd7dc742a4afedb00c95bc9af5d0b1fa00cb1c4010b78a91c00c54f2fe047a61fc00c33287c7586df7600bb71d4b9bd4aba6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨477,90340,0xc7f8197f767a4db000000000000000000000000000000000000c59583f1a217a80000000000000000000000000000000000000bfaf6e10065d0af00cfaf74d3f17786200cb5569f2d35db4800cf2c4941d44a5e100c9cc8ae835a30f600cd7214dd242b1eb00c900cb4647fe19e00cb82d4b5815f7d600c5bdb4302eb89e300c916baa17443a5600c1731181ee63ea500c12eba271face1200b7c4792289a37c4000000000000000000000000000000000000c7fa9f1a7c8c431000000000000000000000000000000000000c596cc0f3275380000000000000000000000000000000000000bfa91de862d32f000cf13ea7ad33cc7800cb576e9b63b40df00cd822284e8280be00c9cf1f23c2bb4fb00cbdd860ec7037ad00c902120e5881c7a00c9f6126940fc74b00c5bf16330b7374100c76c7bea0b9e4d200c17047e715ad2ce00bf7eaa7eec9c8c400b793c4f3206cf8a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨511,91294,0xcf42d0adda6ddbd00c7cf5541fe3ab6000cdbc194b4d5e3b900c7342a1019d549100cd0cc3152a1d7da00c54f6ca16b5240600cb0fda36295292700c311c7019d3169000c76b79486f5a94400bd6fcff1099ea5100bf7c2323928e22600b3b7182f63bc88e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,92582,0xc17efe2ac379aab00c18adcb8291b17200c192a85a8816b8800bdf92a02cd72a0000bf234bbe6452a4300bf395abf45e31d100b76bfc04bbd1e8d00b9783aa4ca2f56000b9ea1685376fd5600c97a4938e89450100c52860a77c2c51300c7ff82ce7095e3b00c382927acb8832c00c72d5ccbd0c5cb700c197f7f744f500100c5247c406e1083f00bf475a220fafd5100c16bf088b7a451200bb17e2a1b9d3c8500b98d518d9172d5700b16a248252764b800c17efe2ac379aab00c18adcb8291b17200c192a85a8816b8800bdf92a02cd72a0000bf234bbe6452a4300bf395abf45e31d100b76bfc04bbd1e8d00b9783aa4ca2f56000b9ea1685376fd5600c97a4938e89450100c52860a77c2c51300c7ff82ce7095e3b00c382927acb8832c00c72d5ccbd0c5cb700c197f7f744f500100c5247c406e1083f00bf475a220fafd5100c16bf088b7a451200bb17e2a1b9d3c8500b98d518d9172d5700b16a248252764b8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨413,93451,0xbdda5847a1c844100bde7bac38c599a10000000000000000000bb4c1eb89816c7600bb7a31d504a776f0000000000000000000b5253cd703ef87d00b709ea7add851f700c5d3495391ba22200c16cab6a13e57c800c5394b51ad9a08900bfd8072191169c400c36fcca8467fc8600bdf10c179ce537300c16aeed4567257800bb98d9cd1458b2100bdec70a2b761a1b00b76d9c00599786800b70f8c883ce2f7e00adb984e2acb6e2b0000000000000000000bdda5847a1c844100bde7bac38c599a10000000000000000000bb4c1eb89816c7600bb7a31d504a776f0000000000000000000b5253cd703ef87d00b709ea7add851f700c5d3495391ba22200c16cab6a13e57c800c5394b51ad9a08900bfd8072191169c400c36fcca8467fc8600bdf10c179ce537300c16aeed4567257800bb98d9cd1458b2100bdec70a2b761a1b00b76d9c00599786800b70f8c883ce2f7e00adb984e2acb6e2b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨482,93434,0xbb2e3d3a52b0b5c000000000000000000000000000000000000b7cb3837d013783000000000000000000000000000000000000b1f40dda9f3927a00c31e92f34b483d100bdbf4f3da579cf300c181095292d411500bd227e68b66538c00bfc6fd80c4ec7d700bb34a26060492af00bdc6aa80d9e57c300b7fd31e321a5c2f00bb391a631f7be1100b39c44237e770cd00b34d24e6478ad8700a9f4b32e732bfca000000000000000000000000000000000000bb2e3d3a52b0b5c000000000000000000000000000000000000b7cb3837d013783000000000000000000000000000000000000b1f40dda9f3927a00c31e92f34b483d100bdbf4f3da579cf300c181095292d411500bd227e68b66538c00bfc6fd80c4ec7d700bb34a26060492af00bdc6aa80d9e57c300b7fd31e321a5c2f00bb391a631f7be1100b39c44237e770cd00b34d24e6478ad8700a9f4b32e732bfca⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨575,93283,0xbf61a74e3bfbfba00bb14310e2d9c35800bddba3c1b93b87200b966f15b7a336a300bd188304625150e00b77b6b73369591f00bb14a05d88b78fe00b52d3cebed9222900b76b31a0351386a00af9ce0973d6c80d00af799aa6db78e1c00a5f5d68bab36f43⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨341,98889,0xb3e9d12f9a0018200b3f8f410c5ed7e700b501727ce04dc6700b130c92301e61dd00b15eed4962b880a00b17937b043bda2684a997d5539ed91fb00aba8bc1cc75ac0d00ad16e09fbd5c0d800bd3b519ea4478a700b7b0b94e20321f300bb8ef20d625bb3d00b708048ce754fc800b9b7d60d5e42cc500b504d56723f5da200b7904c6a7c6726300b189e68f6a8d3e000b3d7ea00420ff5000ad3f95067150fcc00abeb61b9f9477d400a3733d6f2b7743e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨319,100058,0xb13306ee54a8c4a00b13b93e58a002730000000000000000000ad952f0d3bbbe4c00adcc65f4bd64cc40000000000000000000a751d652fc2c6ad00a92e8c5db39fcd600b98db07b77eabfb00b50d55de76198b600b7f243e0b1613df00b345df519e61b4900b711ab796e931e500b14187abd9a7f1a00b3fa6ed3ac018c300adf1205ba37517b00b14333ce9bd618500a9a19f88ba9652e00a9515cd58252b76009fe4cfb5f4fc853⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨380,100303,0xad8ccc5f53a08c8000000000000000000000000000000000000ab1aa80065bda28000000000000000000000000000000000000a523e863b20b95e00b5f5ae5aa1deac300b150d0ac8b1cc6b00b53a16c479d14c200af97e47f237908800b35a65b958b82af00ad95083d72b5ee900b1437035c996be300ab38c8898afb38e00ada0f1184d4956000a5da858f457ca3300a5ab28ed3b3cb54009d17194bacb06a5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨458,100570,0xb340dc0764be3d700adaa706036ed53e00b1906d9f87ed2c700ad01401bb77cc8500afb6e7a344d027400a9fa2b73d607bbb00ad92a8d0aaf1a4e00a776e2d6388629300a9ed6c18c639dec00a1e74c88093b6e900a1f15213ced705000992082da8e660a5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨323,101656,0xa721cd15ae9136400a72ac1bcd9d5fd800a730a37c92e789900a361b4651f1ad8700a396b7448a62edb00a3b4ebc41055eb4849bdc27eaedf3952009de85ea30630c78009f3f9bb6cae233900af9c5e7375fa8c800ab0dd6141a0465c00adfbd4f1efd688200a9408e587da57fe00ad10b0f9647c6b200a734a557e08291800a9e48f0648c9e1600a3c816882bbe05c00a718ac4b8904336009f6dc49ce3ec219009f2866f732ddfb10095b008e247ec445⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨297,102486,0xa36d2c8e08ade3f00a3774acb19cf02500000000000000000009fda7b0b2865d8700a10d1992688f4910000000000000000000998ef3f2b6c6250009b5fc69d4b16c3c00ad02d0291b3b10d00a74ef4254684caa00ab3cbeb18e8d2e000a58bf736ecaf2a200a954359cefd766500a37e55e6c41aa3300a73470f78e4cfdd00a12249c913974d100a383a1c47dc5099009be2e7c543c5b34009b9ab26ced3116700931c5975d46dc56⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨357,102521,0x9fdb4b0d78602f30000000000000000000000000000000000009d4dc3d70f7a0b4000000000000000000000000000000000000975ad8c5510ea2100a946e02715b77fd00a3a3f3df378463f00a790a3ca1e29a5000a1f1fa959449ad700a5b0ff67e22e916009fe510d821e26c900a38cf5e5ac2565a009d70b52dd9785d8009ff8980d871975f0099162491a26d8670099063026ddcc0e9008f4b6331b0aee07⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102657,0xa5a3eae6298b92300a10b48bcbf31b0e00a500d2c9ca663d9009f3c3102932e66a00a31441ca8cf0995009d31a077f1d9a11009ff27a165b910b50099bea4472afd21a009d2de87a13498a000952303ec503f57b00953457446f4400a008b419ff84d577e9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103325,0x99648b876318f2200996ee61969d1116009975cef4eb273870095b7af9255535520095f49a3df98489200970b851da42d361008f23533808ad48f00913955777cf674300918d57118ff11db00a30b1dcb2714aa7009d532a323ffb99400a143d50cd6dcda8009b8cc64997862f3009f5742d4ad1a22000997a625979a9e73009d2de59198c976c00971657537fb6f3600995dffb76d70d450091c29ee5d22802f00915a4d9d6cb8ff60087e38e72ad260e6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103571,0x95c62d073e9fc960095d2288f85c211c0000000000000000000932b4a3f7885cf5009350cfbf86006a600000000000000000008bf69a5d25b09f5008dc9646e1039722009f4b5c9fbe2320b0099a451daf79132c009d91a2e890c99350097ec679dfc67588009baca9e3868d9ed0095da5ead3f79d1f00998364460bbcff00093695de1e784cf60095e98c86f256583008f31e1faff2c00a008de82c538ba7bc10085466c3c01cd850⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103009,0x931e88db5f1718f0000000000000000000000000000000000008f90b0c94b3ab1500000000000000000000000000000000000089667361c8bd285009b9244c30cc34540095fe9827bc33de90099ea1b138d6e61f00952d06ecbf461b4009907abe1e0f021d0093244e6c162726a0095e16dd37a4e819008fba66dc163ab1200932f71aa9ab3ab1008b41bcc3a9d66070089af4db83703ba0007d5a444912f9543⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102925,0x97daa1ced20f99b00932cfabe7d99cf6009720ad2cd06ced5009161d6ba2a7f906009533d02dd38fae8008f519fc7e6b05a7009310e00462d5f33008bdb99b5c2bc4e2008f36e331f9406660085c168512c969d70081e757f23c30a520075e7d0dcd448fb6⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104234,0x8b48a6c584135fe008b5842fe2c3b886008b6119aa94ef35a008744c7b05aa13f0008795cd438f5ed7f0087bdb0baed4c170007d269edc7e6c9f1008157c5266e13ef60081d50c090d66a03009511c9941849d9b008f5963211ffd22c009346c5828112b89008d8c64ebc53c8bb00914f3eda670bffd008b671f67f8a32ee008f13facfd57761c0087d6e3d7b71e0be008b08e9aa6ca1bf200830f8e118b18aa60079c3e0e0381168000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106219,0x875777e8e06eab2008765f8a997731c4000000000000000000083559e5f80d61f20083a72faff95732b000000000000000000077bbd764ba4fd83007d627c2952bcc9700912a1ff1fb58c10008b751f92bfcc69c008f5c9a773fced7f0089a2ad824686e8f008d5d1b41a066cfc00876f9b1139398e8008b1bae3988c154b0083d9847b9c2df2b0087220f4ad09abdd007f185e1262923de0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107521,0x8367c7ef2fddc7e0000000000000000000000000000000000007f80f9539cd980a00000000000000000000000000000000000073c9ace4c430af0008d379c30d452436008783fe47da4ecbd008b67fdbcc2d06f00085adf0411e11498008963fbc9ec45997008373a6e7f4e99d600871e7aff95e1198007fce1b14a31e7bf008323d8efaeca5000079a7c757f810dad0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108583,0x893d0580fc2483100838914f02729569008769e0da0eb6dba0081ad7091401dc5e00855e79c887bc4e0007f67b77cfa3b23400830d7a5f6a50add007b8c6e4d7ff9759007dde731f570028b00711191f862b9e520000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 845103842825050948897273844931719058389712563967752989807048300

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
