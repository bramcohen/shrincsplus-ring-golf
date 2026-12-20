import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,35,31⟩
def factors := Factors.ofNum 5247 9686 5916

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53034380049d1d00d53034380049d1d00d53034380049d1d00d73034380049d1d00d73034380049d1d00d73034380049d1d00d93034380049d1d00d93034380049d1d00d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨497,65538,0xd5c1c2bc427113d00d5c2811fb6dd2d60000000000000000000d722370022c7b7800d724cb0c27be70a0000000000000000000d73e1732229ba9f00d751e7079f61ecf00d9061deac3ed51700d3fd8f822fa4dd200d95ddb1d596f82f00d55431f8ec6a24000d9d246d616924eb00d5c302d5941350800db358999720a26900d7266de3bd5c44b00db91b901b83829a00d75e0708cb7b7d100dba01a7be77118000cff58096235d9b70000000000000000000d907a1463e59c9000d90811d45a359140000000000000000000d9540803947c9b000d957146f8a9b1300000000000000000000d973d404785c1e400d98b40d13453c9a00d7521f9b58c8c6800d72adbf0a8ef1de00d7c34415aa1ac9000d78ef331ba95c3e00d92c953dc754abf00d9085e8336348aa00d98e877abd91a9600d95903a9d1521fc00db00d2bc80b1ae400d99996e8972843400d9ef3ba93955c5e00d1f31ca319d2bc2⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨637,65538,0xd7189179b73d04b000000000000000000000000000000000000d5ea052200cf63c000000000000000000000000000000000000d39b584f167253d00db1ae7269d11fe000d703e87396cadb000db32489cad1afe500d7176842481e53700db3d97249eb9b3300d7197dadb6eea9000db2ec4b66bb5cbc00d5f253e39702ef000d9c468b7674704e00d3eda94052eb7ba00d50e3a2ebdd461700cbdd476c7c5bc53000000000000000000000000000000000000d948e20b40f5c88000000000000000000000000000000000000d91eefd6dad83e1000000000000000000000000000000000000d5ddeab86e872ed00d97163cba3a96b400d930e0cd313cddf00d99081312c441f200d947ab444f9890000d9a001f2a02c58b00d949f952fc5922800d98db22833b8fa900d923d9261cfc46e00d928d0be8d6c56a00d71f9f6654dbd7900d34fc278118ff3600cf0eba3454ea441⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨495,69665,0xd9731ab5a7b47b000d920db42fcd1c6900d954327874bf9bc00d90375d8003601900d91ff57e2583c0200d79d2f5f90fbbe900d7ab07f70a4aec900d70ab8d709f5a5800d5c78075311caf200d359ee9094198b400cf43276803c9ea400c95f00d90c9c382⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨354,77620,0xd55d6c92a14330200d564bc0f3c6262d00d5698932cf7918400d33cc4d92131e0000d3627c2eea949c000d377f9a956ff56e44cb6874f734d97aa00cf1b635c6b586ed00cf86794ab557ad200db938b76d93df6e00d752cbf38e24c1700db480e42ce1749800d70cda4cefde37c00d9e14390cf8c94100d56cce9a456b98a00d92c8e03c967f6f00d3859cb3c902f1e00d702184d64d3ade00cfc802d87c2884a00cdbc111a778918000c5481b4df6bd8f800d55e2feb0dd797e00d5657f67a8f6ca800d56a4c8b3c0d7ff00d33db6760d2e2fa00d3636dcbd690eba00d378eb4642fba6944cb72ebb3f664e1600cf1cf4fbc10e20100cf880aea0b0d5e600db0c237a7a10d8500d7536d66e172f1400d9b5e6385d40c6600d70d5e6bd4dfc4800d9426d89cbbdfaf00d56d91f2b20000500d7954068f2b883c00d3868e50b4ff41900d55ef9c917bf86f00cfc99477d1de35e00cd20cf6e9307a2a00c54d6018f1d4491⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨583,83246,0xd307f3578e2a7e800d30d629c14f99680000000000000000000cfbedeaae4dbd2700cff16cc1137ec060000000000000000000c90f7c13006cad700cb58eed3a965be100d96ec9cdb2b53f500d52be3ab5c7eab100d9156e756c0773b00d3b95e6bf4c96ff00d77759a39ddf36900d31126246cc0a8900d5aff0d4a6abecc00d1097198a810c8d00d3570beac02a3b900cd0396939a59f1b00c9e044df81c2ee800c16f033330bc5830000000000000000000d30920bbae1e81b00d30e92426d63ee40000000000000000000cfc14a77f3814b900cff3ebece9693660000000000000000000c9150442848bcc200cb5bb825288f2e700d7e9cf74cfe886900d52d11be423296200d7744cda7f53d4d00d3bb2a8673308b000d5f97e2eee1f49100d3125754b53e21c00d5248a786f9737600d10ab753e7e1c6700d1d3df721498fe500cd0521172850a6300c9495d7b06bc98b00c16ee8fa958634f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨621,86861,0xcf6de3ffc0f2a8b000000000000000000000000000000000000cd2c551fa564db0000000000000000000000000000000000000c5b8b4020af46a000d71b956018a852100d1c80f548d27e1a00d59a537246e548000d1402587d7950b200d507292669992e300cf74353f86a561f00d31bbbb74eea4b000cd49d8eb33633ce00cf96587db6a19f900c7e1f70f76512e900c70de415aab1de600bd56ea25141b658000000000000000000000000000000000000cf70559b105aecf000000000000000000000000000000000000cd2e9671afd7b49000000000000000000000000000000000000c5bff2d84d9a44c00d57bd49db7a8f3300d1cad992b12720a00d5143e2afb6f9d700d14228fec0d8b0b00d363a6e9eaeaedc00cf76ac801d4486400d181e62e6148d0a00cd4c30f5534d37700cf16ab1d7132b7400c7e621db487fb6700c5759b73349e4bc00bd5257d069955c5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨676,89726,0xd30883eaf4e701a00cf3b631a6a1185800d1733a8f1edd23e00cda95b2eb5549c400cfc6c57ab98f21f00cbd021f2054caed00cdca11183b9b0f200c96cbfd5a3afb4800cb1e4301220444800c35b85a42e4e38900c16a359b49839fd00b7eff8b07969493⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨556,92718,0xc7e3edcb3954d1d00c7f45a4ae3cde0300c7ff23afe0b7ecc00c5154454b77ad7b00c548d84113c22b800c5663bab680ae7a44bbc55d40c77785e00bf2f7a802bb4de200bf9b0e71e633d6a00cff7c6c097ce2fe00cb8a8add17a4c6000cf5232f2152aaea00c9fd1fc3332c72800cd85c7464410a6200c9033e80d7f469400cb6551f500925d400c578e1c2583d59100c773668756fad4300bfdce51eb8a5a9f00bdbf43cca6ba7ce00b54133cb6b797dc00c7e818b07915a1b00c7f88530238eb0200c901a74a903c5e600c518e12462831b600c54c7510beca6f300c569d87b13132b544bbe88f3e5c5cda200bf3552603aa100f00bfa0e651f51ff9600cfe243b86dd927d00cb8d48a33b1c60b00cf45ecc649fb76000cb00626c035922600cd79c74d94ee7ed00c90553f377d4d1200cb5e6e18602d5f200c57c7e9203459cc00c777b2684c4b46f00bfe2bcfec791ccd00bdbe2b5869afff800b54999823575212⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨546,95206,0xc50883d822700e100c5113e40f6fcaa50000000000000000000c137322ef71555700c16fd4b84197c640000000000000000000b95c3c44fb5e66300bb801bf4454552700cd2340288da771700c7c336387d9df7100cb7cb7f6762620800c71b095868dc3ff00c9aade5d871690600c51753bfc6df27400c7840a207db535900c195a8e0433b7ee00c3bbdbd1bf2601300bd1958fe44edc9300bb17cfff73e330e00b17e6e8a2da3f230000000000000000000c512ce8aeaac9ed00c51b9549bf604b70000000000000000000c148acf0dc4e76800c181999ea57801b0000000000000000044b9bafec2371842800bba27ad86a1d7d700cfe9fe0039d0a3d00c7d191d10fc791200cf40415f39f2a2600c72462ad7058bb700cd67137cfc9a62f00c521b33015929b500cb4669e4c4be66700c1a79cd2fe7e74e00c7755e30b7a2a0100bd2b156e890862c00bdd6bfbe144748500b1b9f54c15c89b4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1218,96350,0xc126c1420789f8c000000000000000000000000000000000000bd7c43ad4f17731000000000000000000000000000000000000b713b008f9377f000c941a04e2f6cfd600c3efc558702782800c7a0170e4f0b54d00c33404304816c6a00c5cf6c5de74cd9c00c12e63b7652827200c3a7372be9bd7f200bdb4c1c2eba587c00bff33b3a7fcc6e400b910b82d15ef0f000b730b8ba3e838e100ad74facdd6dc6d6000000000000000000000000000000000000c13cdd34c80da1b000000000000000000000000000000000000bda443127dde04e000000000000000000000000000000000000b7776c9c6251b6f00cd0e8c30c4b4d6600c506dab27c10b8300cb5e0264f14db0000c347ca4213284c300c985d3501d890d300c144ae1305d719100c76400d0d8667f000bdddda086d2801100c3a3f25a7d709ee00b93fb6eb706d57000bb0053e3ea85f9700af077a0e9a40e94⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1371,96787,0xc925fdad66f351f00c126ab9524eb55400c77a8d42c1960cb00bf6f0971cd8f18d00c5a2af07078ff9c00bd6a91c9e08c1a800c377fc4f581784300bb02cbbb110daea00bfa496df78839d300b52e007eb4bc41a00b5f1366112d258600a9f26c1bcbec613⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨797,116338,0xbb587ed7b64dd7900bb65faf833c0bbb00bb6ed63a4e5705600b74ba7822b7a6e900b787b4d6b64811a00b7a9ec5a412492344af1774dc0f1676100b1520a605fda86300b1c9cc37505437f00c57ed541cfd8b4900bfc67114cf63fcd00c39a31c3a65596d00bdd226828aff99900c1765b7b03ae44200bb74dee545d932e00bf14ed7ad5d5c5d00b7bfa2d370867e100b9f9193b61a971200b3098b88d70465b00b12921d454e333600a72c7e84d84c415⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,113723,0xb76bd6896e719bb00b778f2e42d05e420000000000000000000b378e71c9df80b100b3bb8d088b528cc0000000000000000000ab77d6d68b4c4ea00ad9dc9c960fc70800c178a15b70087da00bbbb0b9cc54f55c00bf9cde540f28b1100b9d1d5e90a5fbb600bd849cb9c79e87800b7821b5dfe5b31600bb2e3c1314a360d00b3e80b53e5da65500b733a0a9045a7b700af3250c923fe49c00ad3d7db776f428f00a34a0b309f6799c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,112051,0xb393b1d7d31ff01000000000000000000000000000000000000afcc7322e8c2402000000000000000000000000000000000000a91b8969a4b859900bd8368b8ab040f100b7c773e1f986cb800bbafb38861c383000b5e7d5d69df721d00b99f7538962bad900b39ea294b9feab900b74b5b3342a29b800b107bcaaf671ea300b3595da6925010500ab1ee6dc378802500a95b2813e31607a009f33917f3dddabc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,111340,0xb99ebd3f47333dc00b3e5302decfc19e00b7d0979c74fc5c200b30519149db5a4e00b5bfd53ddb9679b00afba876890bdb1700b35f7872c2ecea300ad0995a0b3dc68700af55c9684fe669800a5a9769aeade02100a54a67f03d98f520099dd34761a53a09⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨318,112182,0xaba5f1197fa7f2d00abb599e4f753a7e00abbfe2c193a36c300a78d312d3c253d800a7d84d7d0bec6b600a9018cc253b01b4449f0c7d6aa2db50100a16c4e7d9b39ebd00a1f0030421c491d00b5c15edb243e9f200b103d50b12209be00b3f19e1c47512eb00af13820ae7d751e00b1d4c04961d57b800abc6e481daa8b2200af5f50b4f7d2e9b00a90f20e92fca5eb00ab304bd86d9592b00a3204ee7b988c4700a12a7d467b440a00097326517b2db227⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨271,113259,0xa7bcce5037ad90100a7cc8982d807bfe0000000000000000000a3b63cbe736313700a50417a69bc3aef00000000000000000009b9067a93d016f7009dc39217f2432c200b1dc580a67437eb00ad103bd906285dc00b10586e06af7aa800ab1e6dc07c78ecd00adeada64d223efe00a7d78459c8b909400ab765983469177a00a51f781dbf21f7100a768a2b838df304009f4e6c3d2ff162c009d6392c716c4d110093648ec350e4b43⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨293,113542,0xa3e604e967011c3000000000000000000000000000000000000a107fddf5d50fec00000000000000000000000000000000000099365009949f68300adf801bc87ea5c200a91de0967278d5b00ad148a299a474ba00a72d1384e8b79ac00ab04bbb249eba8800a3f346b3768919f00a7933f42f50169200a1308e5731af52000a3918689fb70fdc009b3bd52ef9987ca00998e5256dec4df3008f52f09db7bdb16⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨320,113705,0xab0d8051dc113fd00a52f69427c359ce00a92737d116b84e200a33eed3797509ac00a71540dbcc05a2d00a10680ea4597b1c00a3a5ebda0484ffb009d2f5b813551d7e009f8ca4cd912f6c10095d78967ae5c3df00957f5c499e55427008b09f6dc36acae1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨281,114774,0x9bef55fae992b1a009d00f4f72d68a28009d070ec076bc72f0097c62f0155e001500990dfd0a08364f10099266e2b3dd4aa6448f343dc38666fd40091993040d76e2e800931593f8a6edcc400a720cfcb4ed0ba500a14168bf24bc9af00a53866e711ff13d009f4ca004266b5fe00a31ed962cb02873009d0b36c94da5250009fa273e1a0cd5b3009935f0b8149fc47009b61674b0db30c40093423ea3c4e73a900915ed1e61f06fdd00875f50a9c18645f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨235,115748,0x99042b6ce85730700990d70c92ffb1f0000000000000000000093f6551c93a9a3b009529fcd12e6b59800000000000000000008bd1c4fd858f7e5008f006ac6392dd9200a32eabdff098698009d4d5f9f1dd707000a1452b58883246a009b570e583197a8d009f2a55fbf3e3d49009913e990b7aadad009bbd04f789b7bda009549455392237de0097a4370d674a65a008f7954b08cdc4c2008da73b85ce29c0f00839d3fcdd559b27⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨259,115814,0x951c3e70dbed9e7000000000000000000000000000000000000912fd1778c922b7000000000000000000000000000000000000896ae21138ca19a009f3dad309b5abbd00995bd95d04ba272009d55d05946166880097672d886378f0d009b3bff74516865a009524069219f8a170097dfae260c0b9af00915e3610b9793520093d653daef9f7cf008b695279dd23a700089dcef6817a4100007f8d6c5514edb41⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115766,0x9b52349dba10df90095701aa9621b50400996bfbe0631b04100937c300c81d666c009750059ba8f007a009133c3cf25c29240093f781b8a267379008d5f2f954e558c4008fd49314eff9c81008714815132f1fed0085bcb76146a16fc007b2e31a0e39a1db⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116404,0x8d27716ddc75c36008d31de8abced808008d38d3c60d7af64008913e8851091f0c008943ce4fed0e60b00895ee22828077fd007f93660d2a12b080083042929eaaf98a008353fa7c1c47953009766f2cf36c9989009185cad644493a900957f0044806d5a2008f8e0192d1e986c00935bd1aab507c47008d3d6f5c6e954ce008ff77f68ed780d500896fe67bf495004008bacda5e58d8dd70083869a398b69a62008192404f83a174c0077a92c30cbcfd9a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116720,0x89311859690a4e400893bbd46187050a0000000000000000000852782973d60be800855d30ec378aaba00000000000000000007bade47f85373af007f249110d42a68300936d47300cf7340008d8b9161e833523009184d1847d65027008b936fc20500d30008f6246c1ce9af5f00894310ffb8aac8f008d06d43b10a11ea00858075bbf9ad7770087eef2a54fad776007fb071511c60c1d007d31d8b13836dfa006db42bdb559d050⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116427,0x853e379e7450bdd000000000000000000000000000000000000814b00cc079b28300000000000000000000000000000000000077c0752d53916fc008f6d92d288b784600898bd00a99b9ab7008d86788eb21df9d008795a2acae74439008b663a01c627c4300854703d40444b4400890cbc0ce65990400818051bd9ea26500083fde582a555b15007b5ab07f3397b090073718ce60f10f3a006585dee0135f61b⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116402,0x8b6f145245d51b900858d767826634c00089876ba86ba87230083960e528a54444008764098a58235d7008141e65e56ecabc008502ababedad24a007d5853ff8b338ad007fb47e73011f9310075057fa15789b8a00699beded89482b400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117875,0x7d059d82a010ed3007d147f9d493aae3007d1cece860a44ed00776e9abc2d6db560077e3ebf5ec5705f00790ed6f0ba7efaa006b431e582fc3029006f8b201c0917bd600710e7545494f3ba008769997f780e69d0081856bb732c58e900857a582df07cce9007f84145d1ab3aab00834a1d319814b50007d22aad7f856fda007fb7142f48d27840079211574d246357007b18b82a2b063310071398da96ce6e880000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120187,0x77cefc79885a2b80077e7f0dd04a206e0000000000000000000733493de396bc580073a204440f8b262000000000000000000065e6c5ed8bde685006b9770e52d4ad89008350fc09904b4df007d67de65ab4ae0e0081590fe007dc171007b5dfa1215e3de0007f24e29101ef87c0077f878e833b2d37007b7e7f6d11a0b000073e56b21481a94100770c068d3a80919006d4353914af76150000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121925,0x739d23bc868433e0000000000000000000000000000000000006f2f2a3d0c587bd00000000000000000000000000000000000061f5f1fd4845bb9007f2cb3c4f8a9a7900793f1cba9ca8d4e007d2f6fc79c88f6b007731858c4d249660079faf1c73bd506c0073af49fdc64c93b0077487f052d8bb00006f8ebd9e22a76220071e7e286bf88f6b0067e7161b8fcdd0d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123186,0x7b04aa1b3073c920075135f14b3bf64400790406bc39c01eb00730433ba71aaf0b0075ab0b7ca819ce0006f65b7fedcba06b00730c435c638fa87006b23df03d59d162006d7778db7fb54a1005f2c0832baa88990000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3620727708208494474493048041135713162246946900172817366384591

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
