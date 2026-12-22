import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,58,29⟩
def factors := Factors.ofNum 4285 5267 4462

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34ad634f999b47000000000000000000000000000000000000d54ad634f999b47000000000000000000000000000000000000d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨58,65538,0xd57a22f3532bd1b00d54c3c1b0a7682400d5f8ab36b527bac00d5bb848f2d5eef200d750445b49f682a00d7260a5acca176e00d7be682c9e0542a00d780623ff043ae100d92105d958adeae00d7cba22ba59627a00d91ea131814f4c200d1e7ce4012b8af4⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨48,65538,0xd77a6534f54656700d77cff1f5e82b2b00d77eb47a161e7f900d73dfdc716c8da400d74b947339bc1d400d753528cd88bbd600d1f5260f1346a5400d5005cda8e7dbe300d547810d4805aa300db7ec2afbeb552c00d75fbabdb4a57fe00db9f42c917a810600d77b085076cb01600dbb04c78170d85400d77fde718928dd900db9f868f77cc50600d7583c51df6159500db3eb661eb4032d00d5730b11976db3200d70173da32b244d00cd84fe39033562f00d77678b09759e7c00d779129b009644000d77ac7f5b83210e00d73a36e79a72cf200d747cd93bd6612400d74f8bad5c35b2500d1ddaed41ea6eeb00d3f4fe17a2aba1100d541a33e8addbc900d90fbcfe812a38900d75c5177b4ee42a00d927393652843c800d7774b2abb0452600d933d6f5051004800d77bf1ed2b3c6ed00d928abe5476d2dc00d7547572630b4e300d7c6bb685b780e700d56d2d42da45c5600d35bac18c253f7900cd6e9ec2037debb⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨54,69253,0xd5ff64c8e42789800d70221eceede9070000000000000000000d5413d1095de06300d5528480bb9d6400000000000000000000cfd4cc57d94efed00d18c2b953c7ee6900db92f0be76d407a00d7609888e60dc3300db736681f4ef85d00d73fecc5b86123000db3e08ceda3dc2900d703cd85c6cf97300d9e23ca7c5ded4d00d55dbb33c6aca3f00d910df128d508d300d30661cde077e2100d3118d4768e0fab00c9f7585f9e748670000000000000000000d5f231fe6d26f3000d5f705720a52eda0000000000000000000d5355ef7c31077400d5467fa6081097e0000000000000000000cf8bbb067b678de00d165d4577eb449b00d920e7ce1251a2800d75945f7efc2df900d90b1bfcccc749500d738d5f65dcbff000d7cad0d2aea60ee00d5fa54b9ff1701200d75d563383d348700d5519dc101bb0d200d58c1ca76a5a35600d1e5514356d85fa00cf833cdc7775f0d00c95289b62858252⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨51,76846,0xd3f992bbb84e750000000000000000000000000000000000000d313d357245a415000000000000000000000000000000000000cdc0dd824009a2a00db092758df4568600d5bfa2a89a2c6ee00d9b6ea3bd1b6c3a00d56a913f510d98000d94b7d2d1bb46e600d3fe91b72afa8d600d7b3441757056ca00d32233139b5621100d59c4d9b9dfe8da00cf51c97f735425e00cf6f85feb4ac92000c725cf198728f13000000000000000000000000000000000000d3dd3848ad11990000000000000000000000000000000000000d1f96f4d9a26d51000000000000000000000000000000000000cd555778449e1d500d77edd3f844063900d5ae2788309105f00d73e29031b70a9a00d55a6bff4c3b36d00d5e22a361b3aeaf00d3e21a57ce7625800d53e23c797dec9f00d30abc3222f453e00d32e65d03df8fac00cf178ffcea16bd600cd075c4a270badc00c5728feb4a71311⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨181,82502,0xd578c5e9f1c2e5500d38f16e5ff5188500d5240ebd67b3ac100d32874eb88e314400d3973a72f82c77700d171f236c19b6a000d1e6fa471eabd7200cf60f880b09c06100cf950fa946ce41000cb137fe746f6e3600c9310705b563e3300c167c3bc4803fcb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨351,86942,0xcdd6546d0f99fc200cde36bb4a15f3c500cdec04baeb4f48700cb4ecec83b6b8fb00cb80b8519b8c7ae00cb9d28c8ea644bf00c38e016095bc7d600c5fcb3cb0b2bce600c753a24ef964cdc00d583aaf749b7b7400d1377fb03a8bbf800d517645007851f500cfb2b6be60b16cf00d362277612916bc00cdf1e04600b685500d17294d68b37b6900cbaf34b51fa37a100cdf04716a1a527700c787d3ed2180afa00c5fc06f71b18d7100bd92750bbcdde4500cdd778ee3f2c33800cde49035d0f173a00cded293c1ae17fd00cb4ff38bb7d6cdc00cb81dd1517f7b8f00cb9e4d8c66cf8a000c39604aea0a5d9900c5ff6853b8d373900c754fc935038a0600d3f5f23b030ad4700d138249e3048c4400d36bcad6325e85c00cfb3a09c261ceb500d1cf47e949640e600cdf304c73048bcb00cfe9059916bf68d00cbb059789c0eb8200cd4d100ff7aedc700c7892e31785482500c542598a3671e7400bd978bba8454346⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨407,90057,0xcb2fe8c1f87ed1900cb37d82acfd7cab0000000000000000000c7b9d793175d3ea00c7f5faa05290d4b0000000000000000000c14fcd958789abd00c3559f6da081c6700d30e372ddb193fa00cdac2aeb1ea8d5700d17815d8592fbc900cd2022aa23b7e7300cfcc13f146c988900cb3d5c372ac237e00cdd81b45d2b02b000c90efc06bb3d2de00cb4a0ad421d402c00c3e5cafb7ca80d600c3382735b907ae700b9f7825385227d90000000000000000000cb31405a39d1e9600cb393324e0c4daf0000000000000000000c7bbf3685dba1e200c7f82dee2c5af2d0000000000000000000c14dd06aa0fe3df00c3571567de150fa00d15ebd7a9eb8ed100cdadf7cf694ec2d00cfeaf7e3e04055100cd2159ef4c1447400cf2d82f66f3179300cb3eb97f1ab609d00cd3785da503790e00c9101d2011f6cb300c9b7dc8e9c48a8500c3e7823bfae88fe00c1a1758e84336f300b9cdafe13bd21f5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,91551,0xc7879b7dd60b690000000000000000000000000000000000000c52bce543165a1d000000000000000000000000000000000000bf1d1223cde5db800cf612b70410066800cb15ef55bf53bd200cde3ff6d276384000c970644f63a298200cd23c30094925c500c78f8c3228a95a800cb27e91b8403e4300c54ca1ef97f3e3900c796d6c5923493b00c1005d1c0ab3a8400bf771f2b8a5912100b70b373c8e378a3000000000000000000000000000000000000c789d6e4dc74642000000000000000000000000000000000000c52d3da408264b1000000000000000000000000000000000000bf191698ebcb17400cdcaf30a15e8ad000cb17a10d9e20b9500cd3c44a6e44fef200c97294f530df2f200cb7eb5861f1deee00c791ce5aec4c94c00c9869ba047f6a8b00c54e2767a20307200c70ee0e18ee2ad100bfff53e0538b82e00bdecb680872742200b5e36ddd54de5d4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨539,92486,0xcdff280f92ad29e00c766e4f8439c96e00cd5a52145e25fcc00c5d59046bb8ae3500cb9a70db6cfe49800c3f1ebcb1d7c00d00c9933f10bbb1b2e00c185c4c24365dbc00c700d6d0380b37500bbd99c78d32345800bdc90b67892ea0b00b1e58270843a7bc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨772,93745,0xc10e9cd83ffa2c100c1176c22d67af1700c11d3558d1431e400bd52cd9bbb611d900bd89eb3a4b5350100bda952b24380f9900b5bb5e264fc786200b7cf3a19e2c3fe400b930eb17cda970200c91968f966574df00c3b6a970c7e531800c776ff3748dd74800c319653404d3cb100c5b0aeed636171900c121267c6932f5f00c3973f4d6d3a95300bdbd40413e0da0c00bfddcbf9bb4d26a00b95dc8112f43ed100b7c8bc51782df4c00af84b2eba06efb400c10e9cd83ffa2c100c1176c22d67af1700c11d3558d1431e400bd52cd9bbb611d900bd89eb3a4b5350100bda952b24380f9900b5bb5e264fc786200b7cf3a19e2c3fe400b930eb17cda970200c91968f966574df00c3b6a970c7e531800c776ff3748dd74800c319653404d3cb100c5b0aeed636171900c121267c6932f5f00c3973f4d6d3a95300bdbd40413e0da0c00bfddcbf9bb4d26a00b95dc8112f43ed100b7c8bc51782df4c00af84b2eba06efb4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94643,0xbd400777c0119c800bd49a5dbab40e8b0000000000000000000b9a87ab6d4e1c0700b9e8685d9aee4380000000000000000000b350203638ab1b300b53bb388ab798a800c54c3a25ac827e900c101e58be62d83200c3b6f0b97ffaea600bf4843acd32816500c1f86be58b6b21c00bd50593d00cf79500bfe2d7b55c2f25300bb097f4265b697100bd371ca02e5d9d700b5ba1217dc0399900b527535ecb6e61800abc9f98d2200f950000000000000000000bd400777c0119c800bd49a5dbab40e8b0000000000000000000b9a87ab6d4e1c0700b9e8685d9aee4380000000000000000000b350203638ab1b300b53bb388ab798a800c54c3a25ac827e900c101e58be62d83200c3b6f0b97ffaea600bf4843acd32816500c1f86be58b6b21c00bd50593d00cf79500bfe2d7b55c2f25300bb097f4265b697100bd371ca02e5d9d700b5ba1217dc0399900b527535ecb6e61800abc9f98d2200f95⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨476,94648,0xb9862a6f5016eaa000000000000000000000000000000000000b71a6eb6ff17ffb000000000000000000000000000000000000b114bd78ec8ffd900c1853659922239600bd2e1eeb6d21bdd00c10195b1195722e00bb81d67958cd7be00bf2a00f8e3d154800b98f075bfb94da700bd2147db904812100b73c2dae06a089e00b97c98b27bfa7ae00b1daff99f5602fe00b15a55ec806de7e00a7eea8e32fe5825000000000000000000000000000000000000b9862a6f5016eaa000000000000000000000000000000000000b71a6eb6ff17ffb000000000000000000000000000000000000b114bd78ec8ffd900c1853659922239600bd2e1eeb6d21bdd00c10195b1195722e00bb81d67958cd7be00bf2a00f8e3d154800b98f075bfb94da700bd2147db904812100b73c2dae06a089e00b97c98b27bfa7ae00b1daff99f5602fe00b15a55ec806de7e00a7eea8e32fe5825⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨582,94478,0xbdcad0d0acefc4900b9646abc96c674700bd300b0654c11c300b7c79fe3033c8a600bb5f4c0c052281500b5d51054f231b4800b950a77cc07180300b364c909116bda000b5a58e5d4b2df0700adbc751f9aeea7d00ad75f23ad61532800a3cf24d9cc72ae0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨327,100421,0xb3238bcaeece9c300b32d0c421e939f500b33349d50409cf200af57bd575dd2a1a00af8ef4629fed21600afae6a57290987072a797418cf58ec2000a9b8e554d555ea900ab246a2735332be00bb8e915d71140cc00b70f8be9abf51b300b9ef8cd71fbddf900b544f7f1a263ed900b90aab5d56ed57900b3378a3f99463a300b5d5698473194fb00afc26117764c45900b304bba1e22f86500ab50757b16bc07200a9d91480463b97c00a14bcf5fa2d7c9f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨298,101500,0xaf5c76b2aa1b69000af66d49a7cfb5460000000000000000000abb3960c963129d00abf3f9f98d9c59f0000000000000000000a54a720c33849d900a72e414902727f900b7ddb4d8737fd5e00b3417b1c24181e600b72663424e89f4a00b17dde0994cad5d00b53c0cad0182c6700af6e0d6dcf2bb8800b31b5f9d9d49df200ad0f6e0e5dc349a00af57a1d752220ae00a7a902843f2ed3100a73a35de930c045009da611cd252b78a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,101676,0xabaeaeeafe918fc000000000000000000000000000000000000a92481c251fc396000000000000000000000000000000000000a3123ddb5752f1200b51ebcfacf4580c00af7ee5ee17647aa00b3617c7b8cb286e00adc7ac6aa298bd500b17d7f6cb549d3200abb84a9a988e63f00af5a000cf2c999300a946b3819fa18b500abaa39d5482cbe200a3cbff7719da90c00a3777e36c78c5e20099d1e9278f31d87⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨436,101859,0xb15dc19805176e000abceab67fb63b2e00afae2a56d86690c00ab1292dccd1140400adcdf965751a72200a90730ceb640b9000ab9c0c5f09079b600a575da5caa8169200a7e20fdeae70b7b009fbda37a0136c9b009fa2b72219752fb0095ca1a96234a67a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨290,102888,0xa51fe57f5511fe300a52935b26eb69e100a52f5392346431c00a14fb5927b193d000a184930be9e9eed00a1a2b23c4f6c413729999c150cb0330f009bb0c653e3e6103009d1d5cd67dbeab400adadb569f7c168400a9181bcb43613c600ad04ee1c3e33a5e00a7478af1ba0367000ab12add6c0db72400a5337e640203d6300a7da66f6282c02300a1b5cf7aca1c99e00a50542f72430f52009d47937b36ee578009bedff832cd8efb0093539467b694c74⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,103649,0xa15c59b278c554100a1668f959389d9000000000000000000009db0fffad3ac254009def2dcd21cc014000000000000000000097534308c9c27ae00992f28b2668f55300ab01f87a892661000a54cf4c244fa58300a9379e7145e609800a383d1aca15416400a74880854778cb200a16dac564e9301400a522371eb576909009f0c4954d1cac7a00a15db739a0fbdc90099a5c5ec6433ee200994ea9f5521403b008fb8438a98cd9cc⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨326,103585,0x9db4b452e6b7ee00000000000000000000000000000000000009b27599dc30e589000000000000000000000000000000000000951dd7c352830ee00a737f0ac7cbcc3100a1902ac04058f5900a579ccd2dd99f96009fd426ca0ff190e00a3917054ec10477009dbe3fa7e2cd99400a167aec2af71ede009b48af4e4fc249a009db931e81ae54230095d479f23c6c6ea009597c8923be4132008befe82861a6be7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103595,0xa3805d8b1ea4ea8009de932f73b2084100a1d138a3d7b3c1b009d1de7dd41f6d8f009fecd9c251cb1d1009b0ef177ece2fe4009db34ac773211ac00977f847a120ed8a0099fd1472fb04ea90091d48ce5309483f0091ce71741ad4eb50087cf2c00de6ab36⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104183,0x97234901f13c67200972c76c835890e900973296e746c9806009350e6a24bae8e0009385354c2493d1f0093a2c750f31b827008b1a8c4cfa70a80008d9b3be051e6ff6008f113e87177df4e009fc960818b7ab35009b21ebde8911ec8009f11e970513acc300994e70571ba74b4009d1cd94611fc0ef009736a55cccd71810099e6791c39675920093b55cb4784837800970892e3f7e9179008f3c22f5444ac5d008d3636c413f1401007fe95f27382fa95⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104770,0x93453ea40baec3200934f50196d148ce00000000000000000008f7ecdd16b6db18008fbc2432dba9a5e000000000000000000085e69f45a8828850089aad8f49234f9d009bfe1880ba3855700974231406d4d4da009b2fed05fa54e1a0095720175bf40a6800993b4b291bcad3400935639a66064820009710283ae110f5a008fe45cef0664dc700933600f4e9a9c7f008b49413a045e94e0085541bee3a940f2007921e16dcd850ff⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104982,0x8f6cf0e9a275a140000000000000000000000000000000000008bbb512413251d700000000000000000000000000000000000081e7733d2f00e1b009919c73fa66309e009363a1a0007302f00974eecc55f591910091974b07f5459a7009559f8f15e5e695008f75ce38590874100932720a7c73ded0008bfa66bc4084405008f40b599b07dc710085f295053e21284007d0a8e24ecdbe1c00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105777,0x9532cab1df198c5008f81f9965521f010093689d7f1de81e8008db3c42eed3d6b400916bd24c4c00dde008b81a74c6c7b760008f256e5ac2223170087cd5b03530d606008b0d8689785c666007f1b40be55041390000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108122,0x873f325ea616ab60087510714c3f45c800875b1fa2b1050910081d191adb25b777008337612cb0244fd00835e12cafa47a5300755dffc5f81402f0079abff1032548a1007b24f531bf6b4f100913f44f937ff782008b8df3dce55f177008f6c3af03861ea20089b0cfd0d1f9d28008d5ad93aba205d900876200b2cd9320c0089f2dbd775a154300837684af71ce45600854118f33aefd07007b53a361d0866e70000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111348,0x831617c960dcbf3008325312424fed8f00000000000000000007d6fbd270403fdd007f001d66a6cdd8900000000000000000007107a2591008aa80075b95621f4c0e2b008d319638ffbdb530087781b88cebf23c008b5143ee4886110008589e41d93d56010089333385e8d74a200832f3282152cb690085a7a0b589369d9007f2c97b908088ed008125915c1d731e300775e396c900d05e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113964,0x7de0dca695a819f0000000000000000000000000000000000007957e6fa7a0f5270000000000000000000000000000000000006d0fd9f0331326b00891107024a8ab5f00834ca468393d6dc0087260ccfa2a6f8e00815326a6d8f0b0d0085041b144a00bc5007df6c095961891d00815e779233379940079d3fe67ee8317e007d016e329f22b02007307cdc5dc6eb5a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115920,0x83d0d17b76fe4ba007f19085c7cd169a0081eb5b13f74e62b007d188cc1a6e6e9a007fa77b0aac1b74c0079908d6434b48bc007d12622b0d4a9a400754223a1cde179d00778240c26bfdc62006944fdf49c800260000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2886307315689405061169036348233557900707790600096662604968171788

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
