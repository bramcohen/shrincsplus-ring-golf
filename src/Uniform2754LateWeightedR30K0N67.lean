import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,67,30⟩
def factors := Factors.ofNum 4263 5128 4421

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3421b108878dfe00d3421b108878dfe0000000000000000000d5421b108878dfe00d5421b108878dfe0000000000000000000d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨46,65538,0xd5d4d88bf33f407000000000000000000000000000000000000d73195017b079a2000000000000000000000000000000000000d7654dec9eb1c4c00d9109f04b92015900d508ec3c5cb796c00d96be4928ef375200d561c2f7dd7c9d300d9e53d8e6d82ba400d5d55a41d07563900db42bc06f75ec3100d73337d910a56e400dba5a51ec56a9db00d7716dedcacb54e00dbc43ef9d400d0400d30b844990ebf6e000000000000000000000000000000000000d720b1fef38eae8000000000000000000000000000000000000d7781615d7c2598000000000000000000000000000000000000d7b68b5e89ab2d400d5745ec40a4a44b00d546730019929c500d5f0fe4e03ab83100d5b3d180ad86c6700d74b38beb18194200d72103310b47d2000d7b8017bfe4c72600d77a2274be9271900d91d8a926f4c15a00d7c5b97001612e400d91ede8ee6ce89f00d31f5c66b830195⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨137,65538,0xd79f057ff71705200d75664acd4903c600d7c3f6fd6af864800d771fc2753af2e000d7d9983828d927f00d778c86a834a1ed00d7cd90cf335afc400d7565fb8c727c1400d76d7a98eb5ab3f00d580f945407961f00d392a3221554be100cfb56b1e517d831⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨419,68863,0xd5f743297f4670600d5fdedc4acb106300d701274f26e1e2a00d535a913b9961f400d54dde0b173427f00d55ba8fd7b2fdd200cf962823ada882600d1a6a5bdc73636e00d30ee8cd526d63d00db89f9df689e32100d7590cd1526a39700db6d3059cdddb2300d73b1e0b76811be00db3b5c1d378756600d702a51f7e9079800d9e521205293e6c00d564699a379026200d91df3eb52f596a00d3336055c23b78700d3a474095de5bcf00c9bae301a5b5e6600d5f3ccf1ed695f700d5fa778d1ad3f5300d5fed866bbe6b4600d53304c1160905a00d54b39b873a70e500d55904aad7a2c3900cf89a7a6b4254c100d1a0657f4a749bb00d30bc8ae140c96500d912ece0702e10200d756e29a67ebe3f00d7ff26b36ceae0b00d7391ca35463b6f00d7ba94a715c315600d700ea03b5a1f1100d755a9182b8cc3900d561c54794030c900d59301484c4e4ed00d330403683daaaf00d111c9fa9d867f500c99ea524967733d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨633,75944,0xd3fd083c2fabd1100d5020fb4cbd454d0000000000000000000d310c1534ddf61d00d3253ded439d1e30000000000000000000cd2a861fd6589ec00cf1bb5aeff3d3b800db05b354bfe8a3b00d5bad76b5118b2f00d9b59ef858ed15000d56aef27c534c5400d94f99ce0bf59d100d504812f848854000d7c3547e26fcee100d332af848f21b4000d5bcbbf90bd0f9800cf86c675e3cded200cf288aa5a086fe500c70b44538154dbe0000000000000000000d3f500d61cd9a7300d3fc0dc453236110000000000000000000d30b0649fcc644300d31f67c7a4bb5580000000000000000000cd1270970a29cf900cf0eb4771805fab00d76fad234a4a4e400d5b4f405b7eea7700d73490ce0744b6d00d565df68f0ef1f800d5da97fd5488b6400d50074df4d3420000d54077bafdcd24400d32cc82adedab2e00d33c93711c5cf9600cf792e6975fd96e00cb97307e67787ec00c5ab102e47638ed⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨494,81095,0xd1afc09793aae34000000000000000000000000000000000000cfa4d9c281a50af000000000000000000000000000000000000c9f9f48565c4e8d00d90b11a5572d85d00d3b927f6627fa5400d7a0c7d8c3404cc00d34ff418fa045b600d725cd45151cae200d1b52ba6ba0ec9900d563a97d53c373100cfc16f5bdcead4600d32c21c5e8a07ca00cbb0cf1d9b0c96e00cb6c52c6989219900c3118e02c500b52000000000000000000000000000000000000d1a32b1b86c79ee000000000000000000000000000000000000cf93eeb6bb6f304000000000000000000000000000000000000c9bc65e58a4148100d578e7698b4e41200d3af227b23c6e0500d52763856bf747500d347a65cc70463500d3a1d4a6c7a7a1200d1a883f0b0ebe1e00d1fc835ae03ce6a00cfb0263742a7f9e00cfaf3bfc6e4870e00cb8eac9bea9ed7900c7f954f82b13d5200c1af8bd7c5f5342⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨415,85301,0xd3435c1caf961be00d164b5512f940e800d1e0b62ae33f0ed00cffe5b6ca018a6c00d13d7d99ce8708900cf2ee96c8de95a900cf60fac10e7a69300cd0d88e2db8e60a00cd0396cf4b047f600c764bbab3920c5500c5262402c57382a00bd78cca8a6e48fb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨284,89077,0xcb6c2950505e5c100cb76e15730faa8e00cb7deb89f8a3d2d00c7e5281d629ac9c00c918b13624d96d100c92e68b46d75e5184c129988ee91d87300c35575478ee04c700c3c3e32afac121600d345d124430940d00cf0349723a0b36e00d1c97b4f580aad000cd5fa14ba4d57cd00d1184b02cc6f2cb00cb82b75d57df7fa00cf183f1f25aa4c300c93c308f54b0f0100cb5a8b94db3a0a200c503bc499495cdd00c349bab2ca7b42f00bb1a37ddefb00f900cb6d0f98d08120400cb77c79fb11d6d100cb7ed1d278c697000c7e6db008164a3a00c9198aa7b43e5a000c92f4225fcdad2184c12eebb941a241200c357390e189900500c3c5a6f18479d5300d1a04e2afc5a1e400cf03d4fb023a93b00d12604d821dee3200cd6060f5b0e0c2000cf6a19847abc4d700cb839da5d80243d00cd6d9d28cafd17000c93d0a00e415dd000c9cdec1ca26190500c5049e2cd97227a00c1b35f77f2b5d3900bb1cf8625d64b7e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨393,91820,0xc7c5539f79db80b00c7d1d6445751e8a0000000000000000000c539a828250332800c5668780d4ea9be0000000000000000000bf021f5d0de617700bfe15987896609c00cfaeae31b92bd2600cb528dccbfce54c00cf257a7d80cd77800c9bd38bc6eeaca000cd5d562192d76c600c7da8a297e852b400cb5a25fc1dc047700c584668c169e32b00c7cd9f87bdafe5e00c14f27fc5e3bc5400bfd89b7e527019f00b783d669b5df7350000000000000000000c7c73654dca078000c7d3be4cffc6daa0000000000000000000c53ae5e95401a8d00c567d6b0bffaaeb0000000000000000000bdfe5d125a4293b00bfe20bdcaa1398e00cf13bc5f71cddcf00cb53f9684feac3e00cd7a115f00b978a00c9bf1000275384200cbc3f92e4c6f07100c7dc75d2f0c398b00c9c33df8223468c00c585c0cbe5dfa5c00c73075fc795715900c14fabbbe3fb99900bf3a6330e2c914a00b7660cc58489924⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨469,92954,0xc51e6d18df247de000000000000000000000000000000000000c1ac5e0cc04dd82000000000000000000000000000000000000bbc06131f907e3700cd0e962db0aee1d00c7a7477d9aa3fc800cb6cf94b9944b9300c713b7ebf9d2dc100c9afa06f84c1f7c00c5247b6689d4c2a00c7accb35b1814b400c1dc8a4dce2e01200c5223481128cf3700bd7673376f451b800bd2bbc1d473879500b3c10faf10ed864000000000000000000000000000000000000c525e8c6861b221000000000000000000000000000000000000c1b950068dcbcd1000000000000000000000000000000000000bbd54b9df39dd0200cf30ac98f230e9d00c7b1ae4cae8719300cd9af3b35f53a1800c71a75925843c0200cbe60065913b67600c52bfbf06820db000c9e2cfcf351dd5200c1e998f5eba184600c746c39e552335200bd82aec5f0e363400bf517e8ff77156a00b3b34f3984c2c62⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨955,93356,0xcb78a6aed1c52a200c5115029f68cd7000c9f9ab19364e70600c362d2d7b82625700c928ec26b812fab00c1767c5e1d002f700c7224fffe712ba600bf28c17dffcb2c100c37763eae36d6cc00b9a0e3f467d979000bb810fbdc83d99d00b110ba77f43e68f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨597,98840,0xbde4cb1c2f23d4c00bdf3bb99f0fc80800bdfd8b6af443e9c00bb32172c7c6c42d00bb5f8b91d673ba100bb7971d44dd2d9300b3b8f784c94c24200b5bc933fab29ca600b72171b072a3a0200c7359f4554b1a9500c1aa503c120a96700c588344cafc30db00c1047517f94054900c3b1676b8f7e69800bf021d59cb5c47200c18cd23e318d21600bb89e12781e46db00bddcf652e971e6c00b74a8b6044b87c400b70512771e2da7900ad9c4381f80be4c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨326,99951,0xbb33c1b9764f31900bb3c363568384f90000000000000000000b79cd3812d5623700b7d3aff29c31f450000000000000000000b1620afa7bbb88c00b33c465d52d90dc00c38c263d89f728800bf0b934cb93ea1100c1f13424bb0952600bd4484572693fcc00c1122cf8d1df3ba00bb4218e1dbab5ee00bdff7327e696b3e00b7f82a814b98c9000bb4c0e7b153418000b3b1f2fd92f4ed300b363bcc4eff8f4400a9fd113b23c019a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨381,100114,0xb792a81c54989a7000000000000000000000000000000000000b5227e2aa8d42b6000000000000000000000000000000000000af30000d8566b5000bff94673a0131c600bb52602472866ed00bf3d2665e33a7cc00b99b1b90c9f0ea300bd5f67007bb86ee00b79add32346f97300bb4a8d4c252885200b540affea6dc65600b7af47abd96ba7000afee7c99943a0fb00afbe25fb63cd6ae00a723a2a8ac62981⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨459,100378,0xbd46f16dc2d77d400b7b16c22614ce9600bb98fd3f890db9600b70637e4ed62ed200b9c20761af2194300b503531d42b1e0d00b79f25e5ed97dcf00b1833e105653b7d00b5004ccec4cbc8a00abfa50d37d9560500ad03073778fdd8d00a32b52805825bc1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨326,101530,0xb12af4671258ca900b1342194b57705800b13a287438abb7000ad6df860d61dce200ada4ba8d0b7201100adc3edea1d24d3784a5eab2a5cf3604800a7f997dc06aae0900a94b29d53a4859a00b9a859cc8194c3a00b514e2f3099944800b905ae1fc78c16100b349876ba278f0d00b719b189465c5e700b13e439a648942400b3f5febb0a3adf400add7ba68b468e3300b1238e1cfdb215a00a97b1fe277750be00a93277b3c3938bf009fbc4922ce973f6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨296,102467,0xad79e4e80ff31c000ad844ee5d93a0380000000000000000000a9eb4e9c062042f00ab169669c5d7f040000000000000000000a39bffac77ab87400a56b55a83b772b300b70c4e259a51dec00b15a144ca2e562300b5487168736bc1400af99482f1b5a11800b360fd1bc1521ca00ad8b8e8ffc5ae7d00b140368b76b861700ab2c7d5d860c77500ad928380866619300a5f3689139baee300a5a8e2b8202f6ba009d24771951797c4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨353,102597,0xa9eccb6a1792d07000000000000000000000000000000000000a759c6015f699bf000000000000000000000000000000000000a166648192c851d00b354870f11e218800adb3e23d488621e00b1a110ab5f9849e00ad0242554b2368900afc278c02a34b5900a9f6e29a0c4dc1e00ad9ca6e99418b3b00a77dea64643b2e400ab05ee6b70649db00a31f5f1abcc994500a30f5a1e1f7def9009956c9040f1a336⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨418,102797,0xafb712d2423bb9700ab166af0b40c6a200af0c2ed0e2ac5e900a948ee5e475efab00ad201c7216d0c3200a73d9430c479eca00ab03932eb50e1b900a3cf8947c4981e300a739fb495f80e5a009f2e1d99e03981b009f42a7109545aca00956e57279e22fd5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨283,103820,0xa371273ab9344e300a37c641f651bb3700a383c59576442d6009fbeca6c615481700a1002b37397b6c700a112d7b9be5354d84993503de1470cf5009b3593e2d28a2a9009b931986bbed23500ad1ced569fab46f00a7644e18fafe97500ab57d03b0a6f3a500a59ef2382533db400a96a6da874ab60100a388ccdc70cf7ea00a73d00aedc70a5700a11eb14403cf92b00a36cb1b8b446741009bcc560268e4b82009b8fd9dfdd6b2e500931b48adc614a91⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨264,104549,0x9fd8a05416af8ae009fe57336125deb800000000000000000009d315959bfcef1d009d591f001534b19000000000000000000097086f58970c4500097c7d2c5beba24300a969afed3d5a45700a3bfeb9d4dec63b00a7b2468c496a87d00a303e6b6879222700a5ca925583fd03e009fee5fff6476cb300a399feeab34191e009d738f6452914e6009fffeb2fe28532b009935d9a0f4fbb5000991a9af1d41ee83008f7d6ef98ee00c5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨320,104465,0x9d38cc8bbeeed3b00000000000000000000000000000000000099b5163894ef42100000000000000000000000000000000000093d3bfaa0484cb000a5ceeaa8e33898a00a11ce8c4c149dc200a516a7e457d0a33009f4c102793b40a600a3287886d4a36b7009d3f11b4dc720ba00a10c67ca32e42030099e12cdac274a96009d5373816b5bb4400956ec49eb76c6730095721da14e0f0ce008bc8f748c77b6d7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104494,0xa32dbfeff851d71009d70884fdd7beba00a16af54a92779ba009bad035829a3ad5009f80de7479516b0009999bd215a6461e009d5797d26b1c7e100972a1fca1e3573d00999fe09fad9353f00918e43088c8b4640091bec2094dbd9e60087d17b92b38bc95⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105078,0x95d17e124bd44890095df5f8f6d2ebb70095e8a2fae370dd0009316c704cc6877800933f70242d171670093566ca226f0613008b0e62cd1766359008d6ca7c99667598008ddf9ebfaf65d55009f79ecfc0f8b5080099cbc31c1c50308009dc1e75fad923b60099082ea26c5c69d009bd491ced2d52cf0095eec568922e5820099953c01b66d97c009364dec026742c60095cbd0526e3b168008f144499b1460de008d4bc0a57d7290000812ddbf15b4894c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105682,0x930f21b0c8e261f0093170620b37c22700000000000000000008f49d1baa6287e4008f7ac99ae8f4f2e000000000000000000085e879c54d19d25008981d7cea2cfbea009bb8a8205ae632f00970b13687e96877009b04e406a164b19009531738fb5eca2d00990ed364a3dc10a00931c6f843fd29d00095d83925af37e74008f9adcecdfb8cef0093151ad0b75532e008b24bea76c7b0cb0085b32e00719e77d00799dae5ce548cf2⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105988,0x8f3b08ee6185d0d0000000000000000000000000000000000008b86fd5ae42fe0900000000000000000000000000000000000081ede5b72b811100097fbee17a183197009333736e603783900972b858770c41c200915e0a09604a611009534b84a8937829008f42392363493f00093087295da5cb12008bba83511137157008f2409c0aa815750085c415a9490f2ee007d8ef28759a6dfb00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107011,0x951ef62ea591b3a008f5a01e8e6f731100934dd4e15d11f9e008d8331243d919cd00914ec3393e36d65008b56152914d37f3008f0dacad6ba877200879d558c297d1b90089f3d371d893697007f1effd20ff85ab0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109633,0x87226ca83eae0730087323da69d8c12900873b323444a4c8d0081ac4162990343400831c8ac08f0d07b00833f3551be18236007562a0d9574d1420079b1a83b9871006007b28d521ad5a8fd009133b54bc4644e3008b6f418bc39fe98008f5a9003c6026c900898adb1e90748a3008d47178907629080087414c4db2757dd0089d4cbbbfc4d3ee0083551bd7e153922008533df8192141b4007b58216059f95690000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113100,0x8302132d2b74ee000830fa889a8af32700000000000000000007d5d571586bc47a007ddfb92ce69610a0000000000000000000710b1eff447e8420075bf2c78925bb56008d2d963304924980087632e5129392fd008b48046f9eccc1100856f0b468d8f7cb00892798cdfe8f9cd008318a9b6e62eed8008595e6d12c0ede5007f18011ab49d54d00811fcee1c3d173f007762db4322f8f150000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115827,0x7dc76eaa24f82a6000000000000000000000000000000000000794f322c165c27b0000000000000000000000000000000000006d13726908837cb00891308d1be3bd6e008340920e7fba1af008723cb1c130e65a0081427121a5c58f70083fedcf80454232007ddb67fd880ff9a00815744b066506c20079c018ab8f50945007d0156d650b591900730b4aff19b1df00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117781,0x83dddd7daa5cfe7007f1472eed3a25cc0081f1d9209c60647007d10721ac8e5301007fa90da00aa283d0079839e89c1bc8df007d13062b5be8ff400753e94d7637e6c2007787613bb6b0d440069494a5bd17fca70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4705951957879801464685738474619757154807443560193638439647795905

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
