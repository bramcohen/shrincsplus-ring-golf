import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,31,27⟩
def factors := Factors.ofNum 5390 10206 6088

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d540890f810477600d540890f810477600d540890f810477600d740890f810477600d740890f810477600d740890f810477600d940890f810477600d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨613,65538,0xd5bf5c0f8cf063900d5c01a73015c7d30000000000000000000d7209227aedca6200d7232633b3d35f40000000000000000000d73bb62725eb12600d74f85fca2b155600d904baa75f3d67500d3fae1ab4a4a05e00d95c0172b1f326d00d552685dcd97d3800d9cfcb08335575f00d5c09c28de92a0500db33d7195e3fc6300d724c90b497133600db8f475e8d229d200d75ba5fdcecae5900db9c15e665dedfe00cfb6368c6d14ecb0000000000000000000d91495e020af6c100d9150c79249d22a0000000000000000000d964a2a7a7b248a00d967d8f9612169e0000000000000000000d9855b1985ea9ac00d99e09d78f0ddbf00d76263b4613b4ef00d73991eb990b88200d7d8fa4e8684ead00d7a29680cdb633d00d93b08410f21cd300d9155d45e64173e00d9a19e26c8f6a4f00d969e2c9d717bb600db0cf33e5074cc400d9ad24f704eef4f00db022dfb331275f00d1ca5c1f738494a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨771,65538,0xd714be8a6c37420000000000000000000000000000000000000d5e19f16a6ce3c1000000000000000000000000000000000000d38a6536171010d00db17a2d6b00097100d700e347655670300db2e94f0380020e00d713fc7c7e414f500db396a6a15cba2200d715a98887ab8e800db2a16b964e3e4d00d5e9e323c882fc300d9ba170560fa54000d3dc4357f41539e00d3d06a20e7dfdfe00cb83e006468457d000000000000000000000000000000000000d9562bf6afc6d29000000000000000000000000000000000000d9297cc62a0fce2000000000000000000000000000000000000d5e3a28fd3de92f00d980bc32650e0dc00d93dd694b63a1aa00d9a0ec1a7dd773500d955619c9f9311000d9b09b926b92f2a00d95750baa41b06a00d99c9ece935187900d92ea2ea3826de100d931afccbfb60db00d724d09f121518500d32fcf81666086f00cdd09611a2bb55a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨528,69765,0xd97f67bddf69b8b00d92a6df24df230e00d95ec9eeb963a4200d90b70b048b029200d927eff3fe0d61d00d7a80788508b4d300d7b420803bddae900d70f1d148c9e39800d5ca0d5534c9d6500d353aaaba2379a400cf15dc59df1bceb00c925cf9728fd75c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨401,77844,0xd55fd9935f8dca900d5675a2e5b7ad9d00d56c47946c7f1bb00d3393f171e0915f00d35f956664475fb00d3756d75b04154d3ccb4332001f0f9ec00cf0f7bf169bcbfc00cf78a16082a403800db9bcc6f8c4728100d759602dc1424c400db4d8ee957c8dee00d710f1350b6462200d9e691d1868358400d56fa2f656fb35900d92cfdabafa035000d38349faf619d4a00d5fab78b6fc94aa00cfb8fb12136413300cd7bfde11c9ec1200c51db4323b3ec9a00d560c94e8a972e600d56849e986843db00d56d374f97887f900d33a65aa0707f1700d360bbf94d463b100d376940899403033ccb4fb1b6ceb66c800cf115b9d0165a2200cf7a810c1a4ce6000db205efd47b7f1e00d75a26791e3034900d9d548e1539f3eb00d711939dd61bdf600d9579f74aa66f8500d57092b1820499800d7abe816bb5022200d384708ddf18b0100d56b8cfbd49ca6d00cfbadabdab0cf5b00cd04ee3f464990900c520f71d9c03bca⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨632,83570,0xd304c9745458d2c00d30a494582d1a1f0000000000000000000cfb19a87ccaebf000cfe44a5ee88a9350000000000000000000c7dfe10dca2da9c00cb440c67659741700d9704b35523fa4200d52caee6ba2e84400d9154851eb7721a00d3b83a5f42a2a8100d7749ec0c2764aa00d30e187d8d684c100d5a89195cb6e8c200d102ee06efaff2a00d34b8c6e297519100cbeddc142ddac4300c9a1c50d081ccbe00c13bf69e8f91fcd0000000000000000000d3063ca9b41664c00d30bbf407ca2e130000000000000000000cfb4a3a8cd9a02600cfe76b1da409cc00000000000000000000c7ef5be4275b30f00cb47b6c00845cf800d9032f0f067596400d52e1f49f3085cd00d78838ff63602d000d3ba6d47613c6a300d708802a38a32b500d30f905bf9a7e9300d52f2d70de0817900d10485e480fbdc100d1dcfc053258cc300cbf1e0d8e27841300c92cf5f81a5811400c13db48c00844f0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨673,87226,0xcf63511c5e2bde1000000000000000000000000000000000000cd1edc72fdb4c0e000000000000000000000000000000000000c581aacf9f6ed4500d717e0f287a3f9800d1c15ff689df75b00d593013788a30d500d139bf112f9c46400d500b4ae27ffefb00cf699c2ca68a5bd00d312221678e590200cd3c15f9814856900cf822df7ae19e2c00c7bdb4c9769dbee00c5cd9b36daf612000bd1ae956d5907d9000000000000000000000000000000000000cf666036626514d000000000000000000000000000000000000cd21ca72244f95c000000000000000000000000000000000000c58d00d4a95af9200d58b1ca6c5afeea00d1c4c8c1f94d30400d51dfd95b4497ab00d13c3a21badfea700d36db850162ea4e00cf6cb239b9e238300d1891750cacad7900cd3f2037698836e00cf17573ac937b2a00c7c3df796d8a90a00c55067c95d82c9b00bd1e36444d8900a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨737,90103,0xd30e8685f57dec100cf3237859f0453600d179d879dc36b2e00cd9ad376f77ef5600cfcba576a1c15e900cbbc615d7b0397800cdca25437a338d400c957afcb089e4bb00cb18459fc5b1b4600c33128d37296e4000c13b4fa3eeaa62600b7899a4d1ea3e64⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨617,93117,0xc7c5de4086f4f8700c7d597d17cfa9a200c7dfebb1f14b67e00c3fa1c7065dc28600c52da7acb57057100c54958a5626a0583cbb774c72435450a00bf05b52d84ced8b00bf642c085d10a1f00cfe1e368c32438300cb78bf1df6b4b6300cf41d82f70443d900c9e34850e2e5dd300cd6ffc55faefa4600c7e6f4f35c53c0000cb4ce219567b9dc00c55aeb0d967ce9a00c74e6490b2ea28d00bf9dfc241fc951300bd6815646dac00d00b3fa7e83983661f00c7c9bd1afff95d000c7d976abf5fefec00c7e3ca8c6a4fcc900c5005eedd3d53d300c530f86256577ff00c54ca95b03512e63cbb96089d3c74bc400bf0ac867ec70f5a00bf693f42c4b2bed00cfdedda3a03f59100cb7b4e30d9f752d00cf42010eae21a2100c9e6ae88505c34200cd72538554c219f00c7ead3cdd55824a00cb531fc10ea50d700c55e3bc3376412900c7603dbad2cf59b00bfa30f5e876b6e100bd75909f669aef700b503e0af92e5c99⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨570,95691,0xc3e53276c6b57ca00c3f5b1103aea82d0000000000000000000c114192bc4ec8fd00c148ce2d9a551270000000000000000000b91c046ad0de9ea00bb45462e286e26300cd119e2dfe46d4f00c7a7024534a1b1900cb6377fe83c216800c70770d312aef2900c98ab4947c59a6300c50098a7a56e9db00c76139d14727f4f00c16c08517c8166f00c3875079db8242b00bbe130b3236a23800b9bd31a7149a76100b128ffac61889600000000000000000000c3f76fce21a4c5900c50402a8b59ab380000000000000000000c12359bcb28790b00c15852c9242bb41000000000000000003cb96e79474b3617a00bb6217ce26ff17100cfddb2186c1dc9300c7b3d8c53607f1000cf364c26f413d4a00c70fc8309b1cace00cd588c51fdec61e00c509ca966ac41df00cb3456f0671529000c17bb81a401150100c7559687df555d300bbfef73daaf9e5000bd849eefd14435500b156198a2e3e1d7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1274,96937,0xc108218c880d12b000000000000000000000000000000000000bd4a3a9fe1f7f78000000000000000000000000000000000000b5bb0cfb53c685400c928026b24aec3600c3c7222bd8f099800c77c2ce937c000800c31864937f7279e00c5a2c16fab3ebb600c10f3ab55c1482700c3782352dc8b6fd00bd7e1db18b1b6b900bfaf3869dbc67b000b7c711c7f6fac3c00b5d9c45bbca8bdc00ad1a89358cb39b5000000000000000000000000000000000000c11b2f6cc40c727000000000000000000000000000000000000bd6c0338d2c0757000000000000000000000000000000000000b7302f684ad7f6200cd0264dc772d6e300c3e15a331e2789c00cb4bdd5434e262600c3299ef2788106900c96d8acaf283ea700c12271eaf8bad7b00c7485715bcf4d7c00bda0ddc787a41f800c3786c46a810ea600b909bffe4df1c5d00b99d901ff4576c500ad8c54a27084803⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1455,97441,0xc912812bf192d0f00c10755568d456f900c75eac68608a8fd00bf44fd9ae6acc5f00c57f54c40159d0000bd3bfb17fb403c400c3526e99434351e00b9b6b4e7aeeae0500bf6fe5a328b519700b3e1e2d6ce1721900b586f497b67c0e400a9688d980501ab5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨852,119500,0xbb3980a3f4d9e7200bb463dee0ef7dbc00bb4e9bd9ff649e900b71e3c687f5396500b753f2a6565248e00b7728d598cd4ea83cada8b331f95dc8c00b10f0e296710bfc00b1713431c48c30600c580e52e9abaa2600bfbbf5af227d60700c390fd4f5ef5d5e00bdba0829050bf4e00c161f18406bc1c100bb544f20e016c5e00bdf74fa91f4048600b785f8f8324bf6c00b9b1f386f39dbd100b1ad458917a800000afbc240e6e2a74b00a5acdfd4da0d4d8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨281,116478,0xb7410ce003467a700b74d28f307580700000000000000000000b33babb849ae56e00b37672c4e5d1cee0000000000000000000ab19767d52be32400ad45d662634445300c16cc73115c366100bba100f25c520d600bf85e137fccf51e00b9aacaf418c5f7c00bd64077a4a27bff00b7559fa08ede18500bb0b27bc4bcdd4e00b39db7038bf38fa00b702d4c5c66244400ade7ac2b1093d2b00abd23d3958ef57100a1d31280350300c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨307,114569,0xb35a9b6848bbb35000000000000000000000000000000000000af7954d2d5e5707000000000000000000000000000000000000a7a4a30e9f1d04f00bd6a78c3b7328cb00b79e8e7b3a3151400bb8a8893319261000b5b117ebb1d39b000b9713fc4daa305e00b36479c425ab98a00b71d0d6eb8ed0be00afb396fd409ef5400b31c9fa78dfa25300a9bdb2ca78452fc00a7f7a5eb40de284009dabd8a8f59b83e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨330,113682,0xb9782b56e44805400b3ac85594ff44cb00b79c403e45ecf7700b1c2a1cc7cbb68d00b5833ed02b27bb900af72a959e9ef00c00b326cc286c5ba6000abab45f936bd13900af1312a02a2019000a5398b421af1cbd00a3d7f9cfacc37670099359675c2aefde⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨279,114409,0xab58495161a7f2e00ab656713f604db800ab6e045bd71953e00a7365fa647be92d00a772caf0b9bd5a400a79537fdda923523c9d7b904ba0d36ba00a10a389fcee6a8300a16b47ec2389d5900b58c6b870c7c7bf00afbedf00a604fe200b3adf89a18ab75000adcf800ba8f16c200b18b1a69211581900ab73e2cd412580000af1f2a235a58bb100a7ab10701cb805e00a9d988bf2ec3aec00a1a6aeacf9f8cf4009f9dc245afc0cdf0095a2d677cdcca97⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨228,115396,0xa7627860a83ca1e00a76f6f7e905f39a0000000000000000000a34e00b9032800600a38f3090ca38ce000000000000000000009b1a970274c8292009d47a6839aa09ac00b1990fe7c94f48200abc86105176958900afb8612feded4fc00a9d62c49b23886800ad938ed9b420b5600a7787d05245102c00ab2ae52442a76bc00a3bac4ed308905500a713b6d8f88e939009de758857bcf9c1009bf1f35181a5a0d0091e6d438263843a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨254,115592,0xa37acdb23732f370000000000000000000000000000000000009f8b8a2b574c80100000000000000000000000000000000000097b40c16c7de18200ada5702ada4506500a7d349d4507099300abc5cca44140c5000a5e2512e47ecd9400a9a24476f012f1400a38589dbe5e02ff00a73ac4f36363d21009fcb5516beb9b8000a32e4dd3438214d0099c6eb67169865a009913a40961e69d9008dc8544b861713d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115644,0xa9b718693e8ce4e00a3e3d2e390041d300a7d87fd5275272e00a1f30ae375f82a600a5b27a5fcc316f8009f90d605dcbbf9500a3427c7911914b3009bc04cc2dff3894009f25b08896e3cc9009548d8f9fa6eafe0093f6c85e25c5853008946e3fd5567f71⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116349,0x9b6c884aa8357ed009b7a1c92110649f009b832c76e14a486009743c2531229a9d009780e6e3b5f39710097a3779ba2a8a1b008d203f1f983f24600910587c6b05260d009164751fe03869000a5c072b913b95db009fec14851b14c6000a3dd43de9e40870009df449f2a83295400a1adc5f21396c21009b892cc54d56d1b009f317051e8de7d80097b93098e75c2cc0099ecb066bfd66e40091a0aa249e5700c008dde224f19eb168007f612830a42343b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117034,0x976367cc345e76a009770d0cf4ebedcf0000000000000000000933fe0708dd4eda0093823b9483fa765000000000000000000087bcc83c7bd72fe008d060f11e905b7900a1b3f6ccddb53bb009bdc8dbfb5ea10b009fcd86e4cedbd010099e24d9c4741845009d9ef84ad9e94c800977a0efb8efa43a009b2bdb0b08d81750093ade41d1dec19d009707864f3ec774e008da3be2a9961b1d00852690ef004eaa80075fe8bc5c0d44bc⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117116,0x9362d9fb2a70d250000000000000000000000000000000000008f559db1c480a4400000000000000000000000000000000000083b6b8637dc49d7009da4e8011896a2e0097cbf02f7fdc152009bbd9e80a53aa4e0095d1d92ce7863860099917ac35cc7d1800936d819c9a0715900972342e7c88ba23008f95583f94d5aa1009300d607e2be3df008930da91825dd55007b09b2e36a2633e00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117410,0x99950fba57229660093ba24de8eccc3e0097aaeafaaaa22750091bd049e3373d2300957beb3be535610008f559230ed62bd40093096da17af0ee7008b52f1ef700fc16008d9a91d8397e80f007ffddf70a5d18520000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119160,0x8b03a4c569920fe008b136fb5971517e008b1c60d584c9562008541ea7d9b89b450085b56630fed73470085ee40f49fc1ad800773b0293c7a083b007b8135c20e2a55d007d07abcd8a6c0b000957c34121a4bc2e008f9c5b1f68b49b1009388246f73deedd008d937b45adda34600914d040b728c904008b227898e25b592008da48705f2ce2f700870915fa296f4b60087c431992209e0d007d31af57c36fa4d0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121816,0x85abb3d5eae08090085c53e9fee687bb00000000000000000007fd48de4dbd696e008152bf6a5b16b00000000000000000000071da8ed0f10125800778d376d2d43e8b00914fbdd429e37b7008b68a1d8b47db17008f51c360a52ed3a008956e57e20be7ec008d1540115766c950085d625c2fc22ee700895347fb547733a00819309af8c88cbf008385acadd41db1b00793b3676f8e1d1d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124111,0x815ea3f2e2e627f0000000000000000000000000000000000007b977d695faff890000000000000000000000000000000000006de95968d1ffdb5008d195f0e103e51b00872bbdc42f4e936008b156c6ae2d3895008516a3c20276c160087bbd0776581060008170655338ba2690085091b1839b1a5f007d23cbed35a612d007f431a10d0c36540073dadcfbde66e9e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126106,0x87c4270b7f3eecb0081de3f1f6cc63850085b5cc14a1a1ed8007fb346d890ae47d008354c764f7d18c3007d13f432a218b1a007f85e4b460e3b6600776d19df51271240079d10a6fcd94349006b2480be15e84db0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1599397128202125125874665303909542613384893544005385979345267841

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
