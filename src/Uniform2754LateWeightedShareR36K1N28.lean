import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR36K1N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,28,36⟩
def factors := Factors.ofNum 5538 10716 6257

private def p36 : Recipe := ⟨0,65537,0xd1a4b0e08051c9f00d1508d8066a7d4c00d3a4b0e08051c9f00d3508d8066a7d4c00d5a4b0e08051c9f00d5508d8066a7d4c00d7a4b0e08051c9f00d7508d8066a7d4c00d9a4b0e08051c9f00d9508d8066a7d4c00dba4b0e08051c9f00d9014856b0e6bd3⟩
private def g36 := p36.grid factors row 36 Table.last
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) (Suffix.last factors row) ck36

private def p35 : Recipe := ⟨658,65538,0xd7dcd69c97c174900d7de0e42b0ae62e00d7dee080f3f6b8300d90905eb19647f100d90e26936ed7abc00d911344203a4db700d728b586bd36a3400d785ff0a9d103c700d7bb3d02f799e1c00db3c38a154ffb8b00d730f04c057f9aa00db953db31abeebb00d7852df78a9c99800dbfa40da265553700d7df74516dacb1000dd2dce55b35a57300d91330c5b4a878f00dd3f624275ebb6100d7db4c96ee31dae00db9f4c6486e3e4e00cf9eb87ae7b413700d7ded2f673b85a500d7e00a9c8ca548a00d7e0dcdacfed9df00d90a3ee3f52fbb400d90f5f8c4aa2e7f00d9126d3adf7017900d72b7434925042300d788bdb87229db500d7bdfbb0ccb380b00d9c41876422d60f00d732181d3f6184600db21f1c7b6aa28900d786b750af92c2800db6aa1ff5f457c700d7e170ab49a396c00dbb0d9c176dcdf300d91469be9073b5100dbc7a6305c349de00d7de0b44c34b79d00db11b39b02bf20f00cfc62f5e8ae08c2⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨819,65538,0xd7c1a61e3ac169b00d7c4151325b8e1b0000000000000000000d7551260224007400d760606e549c6fc0000000000000000000d3245fbcbf3804300d3d9b9eac0e94c200dd0bb12473fd46600d7e3dc950a2372600dd114e7956a4dc200d7e8b58e32fab8a00dd0799e6c9cdec200d7c5cbfa0e366d200dbcaf22cffcfe6700d767d3e103b501600db2f5bb6ada780000d52ff8fd68cfa3600d3ca0da9a6b5a0500cb730757a9f9b380000000000000000000d7c5f805d6be31400d7c86972ba0986d0000000000000000000d758f7c01e8e7e000d764511b80cec420000000000000000000d32de2f661e06a200d3e41a5c7e5a46500db8402f0dafb3ee00d7e7e567293d23800db8d0455bb1aaf400d7ed020b597a68d00db7fd710de545fd00d7ca2215f33442500db4f4849a69038f00d76bcbe8514690600d9bb13a5cd052d700d5356bd16555a4400d33dfd3a2eb004a00cb494542ce57cf0⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨419,72324,0xd5eda2400ea9544000000000000000000000000000000000000d51e89fdcf2a446000000000000000000000000000000000000cf9185704e8f32000dbbcadcd7e7bb7b00d77f505b76d6bf100db86138d17077d800d749c3aede88bea00db3975eb5d38d0a00d5f1311a6fe943f00d9b395eba6fb76000d52aa44148bd31800d7a73f3e3afb03600d14b250471a617400cfb6cdbade6613d00c7045ca71c8f486000000000000000000000000000000000000d5f57042505efaf000000000000000000000000000000000000d5238c688cc17ec000000000000000000000000000000000000cf98109425b2a6a00db454f2b36ec80100d784a1a58f7667900db1e6ccf4617cfa00d74e96b019a0d3e00d9cdf88a8f0462e00d5f9072887d069300d942ad4c5e9c98300d52fc230ce3172200d73a8777d5fd09200d14fcea8c25ae2a00cf3845ade88065400c5f965f824e7ed0⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨540,79721,0xd962c06a686b7f100d597a5e95cf96e200d9198a7c71bb42300d539bb70a1c428600d7901ffe0086f8d00d397e5986b7a5b300d5dee32e8c9c47e00d19239915558cb200d375f222e01c6c200cd21534eea04bb800cb02605c270782b00c18ecc04bf45f8c⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨607,85534,0xcfff22a2473bd3400d106c8d9ec2a17b00d10b86424a9a04600cd5ee9defd0245200cd97ca68671104200cdb832cd936c0a536c52427a64a03de600c7d3b74f035b49500c9436bb6cd962c400d7990ea7ab41da400d34af7a6aa659c400d72b3d632ae507b00d1d4ad4b979b9d200d57fc011480c53900d10ec0f20b3c96e00d391130e951a69e00cdccc365df06c3700cffe6e956f9e3c700c97a3be0a177c7500c72a3fb6a1b26a600bdbd9c2afe5d61200d1005ff7d73c7fa00d10797809fc8adb00d10c54e8fe389a700cd608ea51d7c03300cd996f2e878ac2500cdb9d793b3e5c8736c52fa81afa15b3b00c7d76536627a12d00c94542aa7d2591000d72ebfe3613323100d34bd07f9c9910f00d5bd7ca9db28c3c00d1d5ecf8d6c736e00d51f13c55c669be00d10f8f98bedb2cf00d32eecaae02960e00cdce682bff8081900cf89b97bb11027900c97c12d451072c100c5c410bc2f1450c00bdc2c2284c40fc1⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨684,89863,0xcd38f6b54c8065400cd41a07a3b0c78b0000000000000000000c9a955b77cd603000c9eb68b6aacc3360000000000000000000c1a79d3191bf6d400c51788911bfd44300d51bb3b20f20a0800cfc2215ff0f650c00d38a910eb99e8a000cf2e23377f5f83400d1de9e09b2c797900cd47a65ec1952f700cfdf401be2eb1c100cb0bb5fe54bacee00cd397168227654d00c5a8ab59e53064900c3569e37967e82200b9f008f8ba93c9c0000000000000000000cd3b024ecba892500cd43b0db1932b8b0000000000000000000c9ad0790c0fbcf000c9ef3c4bbf4c04b0000000000000000000c1b74ec0d1cd45700c51b5e8068e08ff00d3a568a13b729c000cfc4977e39b1a5400d326d2814e8e76a00cf2fdef2220fea200d16739a20689e7500cd49ba01193519000cf6a84a818b6a4d00cb0daa7cdc23d9800cbe03f80c6d911600c5acda10880046200c305f8f0e4ed5c600b9f57044919a2f6⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨727,92300,0xc9779a36f6a046b000000000000000000000000000000000000c7098e96878a163000000000000000000000000000000000000bf4d4a8542d505e00d16433733a9c6b000cd178209fe2a82600cfe27ecfc9893ed00cb6d30967078dcf00cf1c9e91e8f77ea00c97ff977e196ac600cd15b86efd5493600c72c185310ec97900c95fb94b8f27fe600c17e830e2be3ea800bf765d3d7efe35500b5bd40218fbeb61000000000000000000000000000000000000c97b6ab3e3c1b1d000000000000000000000000000000000000c70ceb3a793077f000000000000000000000000000000000000bf5990beb4e67cb00d1090d25bcec28d00cd19f17564c5a1800cf6939029e5ff2c00cb70879783335b500cdabf05c60ed99200c983d41a96aa82b00cba4992c7b65be500c72f992234fd0ff00c90d6df1edf62b600c1854a2b2039a3400bf1fa5187c4eb8d00b5c59d830d81d2a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨791,93892,0xcd3b6ae3f9f663900c94df2be73ab59800cba5e0d863296fc00c7ab6cab9c7576300c9e68187ee7a4d000c5b1f4c4c0d58ae00c7c8c9e12f2f29700c3367c545d2198600c506fe4cea0360200bd065f384c6876000bb0a41770ee8b5900b134cf9105dde97⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨601,95773,0xc1a295089202f3c00c1b1f02b2a94c6700c1bc060696d3ee200bdbfb8314ffad1a00bf0bc3aca9a4e9900bf24c7d52f6753d36b53c7ede391fddb00b7bb5846d97027f00b92ee43a179d42a00c9e5ec630dc33f900c5777dccb2e1d9100c93b127f093eb0400c3d28254b959bf300c75b8ee06b4b9c400c1c2e507178f37500c52e8c41221bb7900bf34a7ae95242ec00c124d6876538f0100b96099287cf4fdf00b727cb5b67f8a0600ad8f5cba10bb3de00c1a95cdde60401b00c1b8b8007e95d4600c1c2cddbead4fc100bdcae9de2e990d900bf115c8318f407900bf2a60ab9eb671d36b5702c6040ffa2600b7cbd624c207c5600b93723290be911400cd330db3477e54600c57c3ff0afce01900cb8e2fb81c2702000c3d8a921d0b310b00c9b73de90e9966500c1c9acdc6b9045400c77e5bb0b0a317600bf3a408504734ca00c372163ecca49cf00b968d8177140cca00b975d2b85cbdee800ada74ed44f856d4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨864,97449,0xbdb23727e382fd800bdc1c0d69c2f0d70000000000000000000b9de7644124b69a00bb1e77319dbed300000000000000000000b1c5364c952a7d900b50fa314279eeb100c703448cea5af3500c18dc534a60a59b00c54a7ec5cb2f66600bfe5741e5e4d35700c366c0fbf04f86300bdcc98a496c2d6c00c1396e1f61e2d6200bb3e0c4beec1d0500bd515929eaf065100b5950fd7011870400b350cecb7ff5ccf00a9cf31638c47c2d0000000000000000000bdc168c7f80b1f300bdd11a9aca6875b0000000000000000000b9f7b1feaeb19f400bb2b87edf82a6220000000000000000036b3310cdf42176c400b52889859dccc1600c947a93a368d41300c1989daf896ce7e00c7a1ad86e870bf300bff390904cf645d00c5c56414660c00a00bddc0dc1cecdb4d00c38c1c74192d34900bb4b65ecf1a053800bfaa56b741b21f300b5af843683785bd00b5a9a7d89e8f1c300ab1996cf4225921⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨997,98098,0xb9ce7c0b0520fdd000000000000000000000000000000000000b71978a8b95fe39000000000000000000000000000000000000af5f534169f2ce200c30d4849dc674a500bd9bf7e59ea899900c15588cfd21dfdc00bbf4c2892d40e7b00bf7269f7f45a20f00b9db7f72e64293300bd46ebc79eddddb00b7478dc6cd7f66100b96dfd61f43cd2100b177aa71faffa1400af7113fa7c494c800a5aeaa776c4ff1d000000000000000000000000000000000000b9e92f6f5152dc9000000000000000000000000000000000000b730ad36a3b83bd000000000000000000000000000000000000afd7ba4146bd94500c5545143985369700bdae84dbff528fa00c3afa10ee48376d00bd069214b9e484800c1d4207c250787800b9f680111e5e4b700bf9d292a1f7e54900b75fb91dd2568cf00bbce892133327d500b1ab1a00df21a6500b1d27047a7e282800a71a14971c15b0a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1238,98272,0xc15f2d62cb3027600b9c572385abc6d600bfbc8409ae7761700b914a2ed686ba5400bde01e41258540c00b70804846a1021500bba18da4b382b4800b3633164cb8562000b7bb64d05dd16d900ad66c278450040800adaee8c7c90649d00a1dd983c30bd502⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨719,122900,0xb510e7c8eda8b4000b51c7371444cd2e00b52408a240e7fc500afd4a724381852b00b1183c0803e497300b132646c4a159da36a7238f2c7ed7ef200a993c45e3cf334300ab14f5ea410cb1a00bf74097fb93a3b500b9a10b04cd0c38700bd784fe31106d6400b79257170957bf500bb40852e9656b9e00b52933278b73fcd00b7b45702fa584e400b142fdb68ab337000b35fc86887e93bd00ab42e88ce5e5b0300a92d7c6967badef009f1af0e453a31e4⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨283,119286,0xb10d359c556386f00b117ecc17c0e9ce0000000000000000000abf1f9aba7dc19e00ad2a65d78cdcc690000000000000000000a385732ac1701db00a5de549dde362f800bb4f647dcb3334a00b5768cecaf0536a00b95d715ec3a9f2400b374e758a3388fd00b7351930e7e42c200b11f6b2444bb77a00b3bdf56a7802b4b00ad4b6f28b97858b00af9797247c0774000a769ee098e9161c00a53eb8b44d423b3009b3483a86a05eec⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨314,117095,0xad18fdb92cbfd17000000000000000000000000000000000000a921d16ae277a9d000000000000000000000000000000000000a120be602329f5200b73fbbe4f257f6000b1658ae2ced098900b553efdcce70a9200af6c295b665c06a00b334fc94f722d9600ad217d351c0009c00afcc6673fecc5cb00a951f575b76889d00abb5d2a50c34e0c00a342b7e37351cc800a152e20ca6e097f0097124d84b3377cb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨350,116017,0xb33f72e77738af400ad63fa374ad790200b15686506abbccd00ab6da4ae7deee1a00af39356d408d9d500a9233f7ab9058bf00abcd886a6271f9700a540c5258df0f1900a79b97666cd1fd3009da8f68efd2caab009d31a79f2777bb30091681d450ccfb71⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨310,116638,0xa50513d89c515c700a50f6236520e58400a5162703fb1e67e009fbf55866b5c6b300a10d06a32c4e1e200a126deecde80a463695d58308e9cc8a900995ec939e2ee7a20099e2561d272c75300af4528c04f60bd000a966828c64db9f700ad59622800e204f00a76b8ba41f0de6400ab352f37d39f8f700a51ac390189296000a7b29a17fc27ade00a137456261e693100a352555fc39094b009b196c5321bf6a10097eed77f65dfdea008dd893cc06d1e90⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨255,117610,0xa1043e523e7217f00a10e36670180f1500000000000000000009bcf32661699861009d17c9a7af888e3000000000000000000093523a97d044e420095a3f1ac7733af500ab4506467d4e01600a56273fdb0b27df00a956c065930b69b00a36518b6b1714f200a73209dc83733b300a1152d4dc6512f100a3b6626d2e3c6bd009d38077c729b352009f7ed52ab2b57d200973d3f6da06b0a8009520c8b3e142c22008b0bdce60239c39⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨285,117849,0x9d0d58ba43f224f000000000000000000000000000000000000990a1781b1d31e40000000000000000000000000000000000008ffec22f54a502300a74490c29854f7300a15f7f0e01dcf7600a55632ee0a0f2fb009f629f5cc68fbca00a333272316d43f7009d1568269a469bb009fbee65c902870400993878af139def1009b97dd8b07fa89000931d21cbfcba3ba0091370ce70a1248a0085e2efc93f0110b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨321,117972,0xa347b34493b069f009d6053d412a6a1600a15910c8da31636009b62fe9eafbc0f3009f34ca4a3aa4033009913ea0f91e633f009bbab0f13533d790095253f6f3d88cb100977e731f91cdecb008d7a94197bb6bf5008d19f439c39b20300813ef7894555383⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨280,119041,0x93e989a76d3107d0093fd109370e3d36009504f1dcc906681008f98ce46d51cca1008febbd6953a3d0f00910d7f4fa96a1093685a999ad39a234900893a4171ebb70080089af7282885676c009f4bd3cdec26269009960ad68f637598009d59149002d5c8f00975dd997867e25b009b2dc35d5c604c20095095041921a93c00979d70b51d7f04c00911c7d8a105b22a00933a34054f2fcc50089f72b694a73ed80087c9a930881c4c4007da6d1362ee4788⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨226,120047,0x8fe5d901a2297ee008ff89e17d50d4df00000000000000000008ba759d11f8f33d008bff72c34b00a8d00000000000000000008334d904c019a0f008579facbe87611c009b48b9644a85bc3009559ccac889f1330099538752258db14009355149a74e7840009728a68735ff5d5009102ddbe1d014a100939fc0c82a9d030008d1d3212826ad78008f63ac223a1d14600871cb8dea91d0d600850c63f80bbb07d0079e2437c33f155a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨255,120148,0x8bf60b8435c88d700000000000000000000000000000000000087e7067049b6c0b0000000000000000000000000000000000007fd3c3ba1cdf4b5009745d2d2d1456b9009154c85dfd4cfee009550f35d1f862fd008f512e787db2c9f009328916008290b6008d0293eca07b9a8008fa74c158f9093600891de7ea3c81256008b7b8ed4aaa64200083019cd8c306f8c00812291f8215ff600075b739cc6610588⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨287,120112,0x93475d2670487b8008d545dcc59dea090091529c6e718c9a2008b50de9b13e9e47008f29ae3be40e7c40089013e900779aff008ba397bea44e47200850d2d8e47f1aac00876566be135518f007d5c07963eec3c2007d0a092018d488e007126f8a02218d22⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨236,121044,0x83c9d9e080481b80083dc0e8b2f297290083e803894a5fa46007f7a86fac2184bf007fc6a77557de253007ff207ba4d577493675900cb1c98faae00792339bd75972ff00798ef5e8ef0d0c6008f4aaf73f8c0e370089545c0562e192a008d524af7a8cd87200874c2c04051849f008b232a61885777a0083f028f8553a1200087893ff8adadc00008106c70ca8e2bc2008328790ad58b6a00079d0e5340fe3da80077b831899f40da6006d91760104bbbb8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨187,121900,0x7fc88bfab8886a0007fda1470f78814800000000000000000007b8b3029b1fa89c007bdc513381403f400000000000000000367325edb4f719aaf0075610ac0538b4fd008b4756e91ed1a2e00854e0238337c3e400894d15481ab9c5f008344a45c8e9307f00871ef4270133a76007fe65474460271200838d4738aab0350007d094b5b4b64167007f5185ff3c0627f007708bf6e4a8f6c5007505936de13fa480069cd0663bb1eb40⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨219,121848,0x7bda5fe24fdb8a800000000000000000000000000000000000077c98fe249190a50000000000000000000000000000000000006fbf514178169a4008744d206a05e9dd00814a04dae952f4d00854b5cce9b6ab40007f4235d7bb4726400832000dba972ad9007be88842eca7e44007f96ae8ddb3cfc400790bf4df0b85dea007b6a5430014cd470071e3e01f155be3100711c66f45e20f770065a6e65de92217b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,121684,0x83472d6c10418a3007d4adefbe22a5a700814e2fb838d8762007b437e05385ddb1007f227392e8b83fc0077e904027ced257007b9587246720c840073fcc6fe1152fb2007757b5bc626203f006d4d94678d5bf9e006bfab914a21d8cb0061203f202f3c68b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,122286,0x73bc0c48df9e79d0073cc9d4ec9e4ab80073d7ab8daa42070006f77a1cda0e2026006fbd05f67137351006fe44068b9fe2cb0065be5dddd91831000692fc9702050f82006990147c0d369be007f497c5a8b04d8300794c85191535e74007d4dcde6993a53b0077417dc24003bd9007b1d6150dbc9f5c0073defdd4a69a0dd0077800d4df2ba2ec006ffce799312e13e007324ff73a0f4d6e0069cd274c2df8a1f0067a641a00289513005d8efd6ad9889d0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,122591,0x6fb5bc1a432bbdb006fc614762178fe800000000000000000006b7e553c1fdedc9006bca44092f818d3000000000000000000061c543c5970b4c300654dbd2fbbb4ca9007b3fa19dac289ef007541b4f084cf3ab0079432ad80927371007336d115987d73f00771565669f93a03006fd158991c6547a00737f4151c16a334006bfc34e5e369b9a006f4615b1ff7aa8b0065f4a9b332b1ed700632ea77fcb0a72b0053452388bcebfa3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,122247,0x6bb70d15f2b144b000000000000000000000000000000000000679f48be39e78250000000000000000000000000000000000005dd26305b83bff9007732620e4f223dc00713457196f84dad007536f4c048cee72006f2b7fc3d23d9f500730d07922c1cbc8006bc41aea81f4faf006f78f84bd911dc40067e8fdc3046d4c2006b4787b7399ded000618949f75bbc86f00592a7ddc65274690049edd36d6202314⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,122111,0x73272bd9a839b64006d2930d9d00b54800712b795eb464ea4006b203fe43f687bb006f018a3e2ea89750067ad46d846140b6006b5f1da7b2378e50063a78e3584ceccc006712589b19dff62005b0f9adac290935004f16cb04f8b8cb400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,123445,0x63516c1dcf6e6ca006365452a607dfaf00637082126f57a14005db6c9525a7eb87005f238c7c91d09d4005f47128343e3bc000514f9b3a117ec4000559a656a9925f2c005718e9239c4dc70006f1836ed3635aa5006918ce9de38dd54006d178840660717e00670a47755ced61d0069ce7677a9379720063782a5674f89420067219099c20915f005f5d83ae2cea0550061554b0d5a5711a005745abe8702a6100000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,125608,0x5f23932342cf22c005f33ea4028f575e00000000000000000005965df8aad08b940059eb79c4fd4408900000000000000000004bf995fb88cdb8d0051a7300ce3d6f650069fa60d3c74edf40063f79dfb3c081be0067ef862f38fbddf0061d346cb495dec800659001441b0f2a2005f3ebbf0f92aa5b0061ed916685519d3005b1edf20c9e3a9e005d3f03e89c0c85500534fd281c14a78e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,127249,0x59fd0787851558a000000000000000000000000000000000000555757437ce85030000000000000000000000000000000000004904ac13c5b04130065b83a347e76c2f005fb35536c72ffa00063a919ab56a5b0b005d8e2f9bb3d4be7006152215c15dd317005b0a315ece6575a005d9e457b2f010760055cb0623f7fc77b00591d37429c6eeae004df9e942d5ce1f10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,128501,0x61749673556feb5005b6ed9bd42e121f005f63d34d6e09e7300594b4ac77e2c321005d16507f26deb970055af511091944bd00594abf45fa2e8bd0051464cd2f7fb2a40053b1bfb134f24fc004537a0aa94fc3050000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 34642798425552627939859823053137318106335044758309981571
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 42116519461571388741451203784131560573319311881614173056
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 50478117192253982282003637287995235003704649541796701481
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 59767284915543458583536995155288751233943869642984102328
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 70024014334833544338990120439239195949503979239738249869
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 81288596026217906752858264307453149584177890480354061509
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 93601622637117597849491660048805743935768651224134825518
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 107003994747334484364114835795371673271520696758912395833
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 121536929325021912876865747094735093640289005518808106160
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 137241970711713691024259948450841547752994471700926411297
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 154161004072388455330843449085002385250965232801770264532
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 172336271248549912163691736918457230794634934407910523360
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 191810388954456956386810968763472342945352369819157560970
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 212626369258925293550319831767865043099122575083601531021
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 234827642297529163718285405829106776971935636057029195599
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 258458081162544508728513994280818272942932491859585798143
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 283562028920580962658458606200429193283552635957853679437
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 310184327710537936612025342108852327966228364260022353358
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR36K1N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
