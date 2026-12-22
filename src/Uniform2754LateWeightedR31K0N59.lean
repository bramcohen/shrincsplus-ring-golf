import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,59,31⟩
def factors := Factors.ofNum 4282 5249 4457

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d349b4c39812b0e00d349b4c39812b0e00d349b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨57,65538,0xd5cf43b906be62500d5d0021c7b2a7bf0000000000000000000d72b991610ec66200d72e2d2215e31f40000000000000000000d74c374badbb87400d76007212a81ca400d90de125e217f6b00d50644525f2b5b700d96838381805c5100d55e331f295ec9200d9e04140ccf3e3900d5d083d258609f100db3f3b04cb8073300d72fcff9ab80f3500dba03d252f2e92e00d76c2722569b5a600dbba0cfd702566000d1c6d306393c0780000000000000000000d7248b4cde6202400d725054a8812e5f0000000000000000000d77a1bf623716e700d77d69ceca8ddb20000000000000000000d7a1d4dcd2f3d6200d7bb38635829a8600d57952b21395c0f00d54b702f8c236cf00d5f795cc978857600d5ba74f871dddae00d74f8d60bba058e00d725586717787e300d7bd7d5ab79289400d77f828d2fb96cb00d9208001fb8dca900d7cac226d8bd2ab00d91e8309db50f1100d1f11ed18e2437a⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨73,65538,0xd72f54ec6eeb70c000000000000000000000000000000000000d70ec341491f7d3000000000000000000000000000000000000d504b7f9a143bfc00db2dcb1d5f855f400d715659b29be2b100db47e5097ce5b3c00d72b6ca58adfbfe00db565820081395600d73047ef4a81fc900db4b42ed694183c00d713092f02a598b00db0324ef96c8a0c00d52f3547a73411500d70bf75fac7d6ce00cf312147309ae97000000000000000000000000000000000000d77f0d461d2e369000000000000000000000000000000000000d75580c8ee8597f000000000000000000000000000000000000d5457d6378be2de00d7ab06d38eb3a0200d75e923497dc66a00d7d09727a55f97c00d77a5289be9e83900d7e5d322239f17000d78044b0f6b4d3300d7d73ce9307d36600d75afaa5e31503800d77004d3f2e3e8500d57bf097453a75700d369e33f1c9195a00cf7413c02fa8549⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨188,69044,0xd7c00ba957e789f00d75d210dd6c3c3000d79fc5995024e8b00d73e24b1f219d3c00d76747b7910342100d704348e099f1ae00d714de64703041100d563c3fb01dd94600d5440a4fbcfc5b400d317ad72cfd22b100cfbedf8f5f2a1f700cb29104e0807811⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨334,76246,0xd3ea168ff3d136d00d3f34bb7d1380cd00d3f957d49b43f3c00d1eb330070d09ba00d30ec0db0d9569000d31d15e985e1ead00cb9392967801c1600cf04681dcd3075a00cf5afb9d13adcab00db056d716032e1800d5b9b01ca57a07900d9b28dcaeb8fa4800d56772fafe91ed200d949cdc780bef1300d3fd768c94a8e2200d7b396660aa51a200d3262e29f57f1f400d5a222f6e3fb64900cf8ff7dbba0338c00cf4a432b9c7502d00c5bd4971e992a6700d3e72784f56108800d3f05cacd2c7de900d3f668c99cd3c5800d1e76157ca9612d00d30cd806ba7824a00d31b2d1532c4a6600cb8531123627d7b00cf00cfbcbcb9fb200cf57633c033750500d778122a7c40c9b00d5b758ca5ae4ce600d739c89e07359f300d56583384623a1800d5ddc7699cc39ca00d3fa87819638b3d00d53d0d1ece18e3700d3244555a261dad00d331b2038df80d300cf8c5f7aa98cbe600cbc4004bcf3822c00c5a79c8f0576be2⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨473,81367,0xd19a4754695bda000d1a1b399a867a690000000000000000000cf7d6fa21383a4800cfa1e7c3f1f6bc20000000000000000000c9425bd7612952a00cb56297024fea9c00d904369468f68b400d3ad20198c385ab00d7947147cc8770f00d3458322be4230b00d71c549f872589b00d1a6d5fad80fcf600d5599d4040b3c9000cfb9f8222679a2100d32bdeab1b241ae00cbe8eec73ea9fc700cb3b63fa92fefe600c3104bbaa84109c0000000000000000000d194af6ee2c4e3600d19c13050d552830000000000000000000cf764d719ef74ca00cf9a9e62ee19ba50000000000000000000c928dcf8d97e74900cb484e82d1b373500d57802236075a6600d3a8497f6a70edb00d5257d0259fea2100d341a5fd5bc64af00d39deb2254cffc100d1a12f7bab3123400d1f9997fad46c4300cfb295e2d51e03500cfb8b560561d11500cbda6659fd8e2ed00c7c04c67ef8593d00c1c8b314032df6a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨475,84935,0xcf365338738a9f3000000000000000000000000000000000000cd13e884cf2f309000000000000000000000000000000000000c713f94138ef33700d5b9a2c2ccf62de00d1664563ba27a8200d5481b22830f0e800d10301c2fb42dba00d3b46353414cadc00cf3b0808530969f00d1ee2da436a41f800cd2ab3c7682c81200cf7f5cae0c1d44400c7fe8e444071ece00c78057367c9c44500bf13eb275fdf524000000000000000000000000000000000000cf2eab3f983a624000000000000000000000000000000000000cd0a6e61458fe79000000000000000000000000000000000000c5eabcece73e7ac00d34006630740b6100d15f682ddd6d54300d1ddcf99a3c531e00cffb373223863f600d13ed4167d8138500cf33530e525a06800cf6b1e18b689b6900cd20fd1eb062a0a00cd1b81cb908b4f400c7dc4c6e122c27400c512df976c2f49300bdc08243f1d1f0d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨450,87982,0xcfe608acd4c612d00cf03b00ea53ffb200cf5d7cdcc82b4d400cd66bf57652d7f700cdbb2a05cec0c6e00cb963552870403f00cbd515287f30a2f00c9532efd1f6019b00c941ca76688f0bc00c387d9b3bc8628a00c134c06fffcaf9700b968a4355f93f5b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨308,91080,0xc7c9701f343dd8a00c7d7cfe4e1f98c100c7e140a9c6f576200c51d82cd490096c00c54d793e49d05ea00c568cd54ebbe8e874bd30a7d5a08f9d100bf6d9425d8670db00bfe6e0f6f36c5c700cfba523e0167a4600cb5cd4f60edf8cb00cf2f18ca8b38bab00c9ccb3b96c99a1600cd67e869f18fe5800c7e7af311a3e5ac00cb594432193695b00c57a24cc6e45d1400c78ce14b3c8569400c1188ec6039a78a00bf44c2fb34acf0000b7053ad8f6f09ab00c7ca90cbae6bc7a00c7d8f0915c277b100c7e26156412365200c51e87589f6023e00c54e7dc9a02febd00c569d1e0421e1bb74bd3679c754f0d8700bf6f7b89604f1e800bfe8c85a7b546d400cf1ebe36b47b6ed00cb5d8dc4f0ed1db00cd8b73e3090778400c9cdab8d2ed7f6500cbd810499d58e3b00c7e8cfdd946c49d00c9c9b0823b63bc300c57b2957c4a55e700c70db4e7486be1500c1198277c78e81100bdb4458a77c831900b707ddb9b4ce784⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨373,93483,0xc50de5994b0002800c515ed81bedf7a90000000000000000000c15e9aef571a73000c1957d4d7fb74b80000000000000000000bb08db35d20718f00bbf36c52739e22a00cd1244410cda11b00c7ac00fb83cef0400cb6e58b4de28ecb00c7133674ab3c19300c9a853fe0631ac500c51b84ff15bff5b00c7953ed783bae2c00c1ba13265690f3a00c3fd1db2e0b2c3f00bd609959070cf6d00bbd0f147e4e23db00b36620e1db373730000000000000000000c51466e1289371900c51c722015298a30000000000000000000c169ef6fc6302a300c1a0e6b1402c11c0000000000000000000bb19c844a1df57100bd057ce2612775000cf38de6c54b122f00c7b4f6dc7c9e39900cda1e8a1130d9f300c7190a56c8a44ba00cbe40d105f00da100c5220be39158eb500c9ce4857c8fd48700c1c589cb4e5c5be00c72262e47af176800bd6c8e027512c4200bf0930dec5a89ab00b364541477638e0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94440,0xc1451fe84d53f84000000000000000000000000000000000000bdcd0ca1af3d15f000000000000000000000000000000000000b7baae65715f0b800c945fc9b1eb9f3a00c3fa8f40ca9e16700c7afd41e9a765e700c343615f07f237600c5f2384b278d85e00c14c9129e41838400c3df06518f4a47b00bf032519e59e36800c134b462558782200b97aa1f5dd22e3300b9159788f66e38500af6dd76bf379ef9000000000000000000000000000000000000c1555ddb2ae5e76000000000000000000000000000000000000bdec1457297403a000000000000000000000000000000000000b7ff1ce5669740700cb73de50d3e50fc00c507d6f81adad7700c9ec9b718923d7700c3517d77226b37000c91c2be3bdbb54a00c15ceaacac282f000c71139169cfe99f00bf12fa3ba00733700c3602765cca13cb00b9a22e9e49e708500bb3ca984f55d6bd00afdbdb9f4a0addc⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨915,94716,0xc7b4e8aebb6c0cd00c13d3c6963677cd00c720840f1cf535e00bf95a861e64b75d00c54b4cd401198da00bda2a15143faddc00c33a53e6df63b4400bb41a4062f3300b00bf83d09e2cf6da500b5b22ca655caf5d00b74bf662d253e0900abedef0c9136b0d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨525,100260,0xbb08aebfd363dd600bb11251ec19b4c400bb16b3ee378205500b742cf89b88927f00b774846527b675200b790d6d85b9805d74afb384adccf9f3a00b1ba00611e6c5ea00b32340d363334da00c364a6217f75af400bde597847d8f7a000c1bcc933f6464d300bd23bb9a72707d400bfe1fa1a7be7f4400bb1a7d481f2fc3c00bdaec7cd03d0c1600b7a2cfb8821203000b9f391ae083c04400b34e3f929aa5d5700b1f3c9cc2965dcf00a966932f5777d60⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨313,101161,0xb7453832037e92200b74e918ec1844a70000000000000000000b3a49cb28f566f700b3dfa662895701a0000000000000000000ad4bbfc3e4d671200af2f3167304377d00bfb650d5df8f2c600bb25893cf26940b00bf0f6d5df5f564800b95ee21d50bacf800bd263d158abffc100b755146b9acec7600bb0c730b6343b2100b50377ab208323800b7509ff95abce7000afa81e2acddbc3a00af3fcf821a869d400a5b123d0bc552a5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨368,101227,0xb39bde647495e53000000000000000000000000000000000000b11ec6d055b50be000000000000000000000000000000000000ab1281cba53b05700bd0dbebb162a54800b766797fd16613600bb4e7189583d84c00b5ada0ca175219400b96c7e18f9991cd00b3a4b4d471c539100b74f7148ffe65d700b13eab2c581bc3500b3a66e86566fcd500abccb583cd18ddd00ab7c35cbb4a539e00a1d7fd413389747⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨450,101471,0xb95106e012ce14700b3bb7ea26d2b2d600b7a06ead103ec2900b308ab9d210350900b5c28a5eed8a4a300b1003ad30a7ce2c00b395e55da8175df00ad7155fdf5dc0e600afe0eedeca9b9c700a7bc7acfcac1bfb00a7a4e2fd1c65e7c009dc7fb45269e9ed⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨306,102679,0xad1b5adca12983a00ad246c010bdefd100ad2a6076c40f0fc00a94bbd7dd897d4900a97ff772b28e95500a99db977817b92874a190f5a7a9efce500a3aabef04c9a41700a51a2b39da0a8ba00b5a5e405767104800b111420fc7d433c00b500caf06a2e99100af407d97e29c68c00b30f63b5cbc287a00ad2e6f117629e6b00afd6e96d344c7d600a9b09b969f5869a00ad0445735a63bf300a54445c48344caf00a3e5e29db6f4a0e009b4881476d6af4b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨276,103682,0xa9581a278fc107600a9621d19a1f8eba0000000000000000000a5ab145ee9b7fa700a5e883a7639aacd00000000000000000009f4973347a316e300a127d67624f4e7200b30096f3a7c657b00ad489e5c39ac2c600b135d97bbab4a8a00ab7ebcef228b47d00af46b1e68404d3200a96916173f4838900ad208f2504e97e200a708b4ce8d4ee7100a95b13c5774132b00a19dae68c1e9b8c00a145896113531670097a49e529398954⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨339,103838,0xa5af7cd12565e41000000000000000000000000000000000000a32246a5e39178a0000000000000000000000000000000000009d136465ab3631400af389fa20d8d60500a98d7b488032d0100ad79a3f7a1c7d5b00a7cfcfa7f1eaa9a00ab9030077b79f1c00a5b8e2c756be37600a96545ad2ef413600a343316322e857500a5b382f5185462e009dc660314143424009d88c8e06ec3da60093d6c8325cdcb9e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨407,104024,0xab82b6f1357e46200a5e75806700c81300a9d2060155ab4c400a51b8c1f71fc20b00a7eb4fe859aa1da00a30b4d70670009600a5af42033efb3b1009f775aa9c1cf87800a1f37abb94143500099c2ba5f9d3f7f90099bc53abcb25327008fd9fccf422ce22⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨268,105058,0x9f28e7c6185b0e0009f325d38ce92388009f38938f4bcacf6009b5757efbb1bc9d009b8c6bc0dc86347009baaa9e7f416e0a7493a978ca4e4a1100095bb0ba3243bc2a0097234927334c48000a7e14d5b266d59f00a32b1e6beb78a3b00a71e6c32c1507cf00a157006690bc28f00a5281a62067b112009f3ccf0bd8adf6f00a1f7c97b058e130009bbddacc6df1f35009f13af812ea59ac00974dfb36e7905fa00970aaa38a08c3c9008d6160c4772bbe9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨242,105800,0x9b6c61200671ac2009b76da8df8b4c42000000000000000000097c15eed8c9530d00990026d75685dc0000000000000000000091656d471afb3ad009339d900d90ba0100a524b2c6fbcad18009f68698b43dd19900a35a9f7aeac457e009d9bcf632c1993500a166f48a5504558009b7e25f2887e73f009f386359be690f0009915177b55eb2a2009b75249b6fdc2470093b2519536dcbe600936d56ad4e833cc0089cf4ae64399213⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨304,105703,0x97cee86c1a4b6ca00000000000000000000000000000000000095360dae37c5f910000000000000000000000000000000000008f2f66ee0048b3a00a1668c26c9a7012009bb7164d3942497009fa9d34a1bf63da0099f803658558262009dbc855a446a6b70097d8cf3be377ef5009b88330abc299b4009558133b5922c3c0097dc165d05f9b95008fe98f596fc42a8008fc1e1b5ba4afe9008708ef42566f7f8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105696,0x9dbf660289d777f00990ff4a8d2dfcfb009d0989d9e5e3af7009737ec3d0bc6929009b145f593a75d72009522e7b35de108c0097e0c52fcd819b700919738a7f1fceb90095167615e114539008bf502d9eeeb8be008d02e7a89057db50081fa7fb1e62880a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106287,0x913cf83b959dab8009146d320b408ecb00914d66c7f1c70ef008d6b7c670be067f008da306b1bff2817008dc26c96a916e2a0085367b6b9cfe25e0087bbe74c5d521d500892643a3d747439009b0d75f468d85090095464eceae3672300993c8dba88758150093716858b8d8ba50097437f2d2a6362b009151c1bfbc9914d00951042a26b5aa97008dd62803a37ba78009126422bd48798d00895420c8fdc3772008764b221044ae04007b18db5de58dcec⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106879,0x8d65c1e06b394b9008d70a96934676c8000000000000000000089a15715a4d823a0089e2e879bcafa480000000000000000000810e3bfb54b177a0083cea55c0e7f0d600972fd3a1adcadea00916e9ed896552120095631e29a7e81ce008f9d340e26fe48f00936a00bfd34b187008d782558d3ed5df009133cfc9ad0c97d008b06f2289983546008d5b397ddee6bd60085638ea165994d1007f97f66ed7daf3b007358e8929a44d5b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107112,0x8995072d0183eeb00000000000000000000000000000000000085e62da0e1dc7b30000000000000000000000000000000000007d0f3bfe6b23c8a009353437324fcc5a008d98fa2f442edb600918b6a8c7545ebc008bcb83a9344fa27008f911bf29a0c78b00899eb5cfb0f6eb6008d50913f15f339500871500703cae1c8008968db582f66b7100810e5df4af6cc7400774c8de1678169600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107975,0x8f74e336f39b0210089bfff6f35c322f008dad852b5d258450087efd78cb61a591008ba91f5e3cd0b950085aefc7ad006e08008950c869fd64a050081fbe04ab37d6580085308dc8b2ad40700793b3943aeb6b970000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110435,0x8166fbbab4df36b00817ae903409069b00818631603b2c1f2007d01c7c264c4e95007d584cebea5f0f7007d82e55e8f8c102006f8580e8b7924a30073dc4de8ba8825d0075460622acfbaf5008b87079467ab71e0085d1555122ed0270089b4dda10771fbc0083efca25ecd49e0008797ce664fec0bd00818de172af9a8ef00851fd6edd2e50ad007d9dce4631a32b1007f6d9461760822a007579f92463db17d0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113786,0x7d3a38476e9ae56007d4b2722dff2d540000000000000000000779a4087e83825100791cc89cb5bd17800000000000000000006b2563fd90ad86b006feb26700d674910087788201b7548160081ba54aab96cee3008596babb0a8368b007fc59096d39f58000836af49897ace60007d565fe6c4a2099007feb1194ba3808000794dd3aaa3a5eaf007b4ff75715d8ecf007185c1111d5e3a30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116484,0x7910f2a9191b9580000000000000000000000000000000000007381fb8d49c4bc3000000000000000000000000000000000000672e890369bbe0c00835212c2d047dde007d892282a16023800816452e3561e05c007b88658d0b1a765007f34c8d9bd4e76f00791d43a8a616d5c007b98546b7790fee0075058777b13cc8e007727f7027fdcf30006d2594511e2684f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118481,0x7f212a565e13b5d00794dbf4ac300726007d2b29c7cedf79900774634938cc4b180079f94b9cd2167c60073c8ff79dd0fb6900774168fb6b7421c006f6ad021cdae5d00071bd824d9b95b73006369ac8474b8ec60000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 468295717881055702711021271286041252595337416167820751975028684

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
