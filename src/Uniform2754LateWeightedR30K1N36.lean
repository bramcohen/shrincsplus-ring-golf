import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,36,30⟩
def factors := Factors.ofNum 5217 9570 5878

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d52c8f91c6088d600d52c8f91c6088d60000000000000000000d72c8f91c6088d600d72c8f91c6088d60000000000000000000d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨474,65538,0xd5c31b102b9b251000000000000000000000000000000000000d72534b51705d42000000000000000000000000000000000000d75280dfc834cfd00d90676afb49fc2c00d3fe3afc7e3f29b00d95e5189440dd9a00d554a473ac6a17400d9d2e5f7381cc5400d5c39cc608d148300db35f69eaf481c900d726d78caca3a8300db9256f5ac81f6f00d75ea0e0f44e5ff00dba121a269c688200d102d90dc60d4f8000000000000000000000000000000000000d9053042b81da37000000000000000000000000000000000000d9535c2ff553a07000000000000000000000000000000000000d98718f4306f58200d74e841ca6b452100d72797b85ba806d00d7be737b94bcea300d78a96fa5ee807d00d9296117873085800d9057c067a7baab00d98a4c941ea1e0b00d955457bee8c51100d9fc47ff7d4a4dc00d99543178f03f5100d9ea9cb44fb258300d1fd670bac492e4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨718,65538,0xd96a2e895146a2a00d92b86f2d6656c500d9889b4f68e9a4400d941e356acc47b800d997bdc4de21c0f00d9441fc3e833e8900d985cd846dff5c400d91eae82cb214c300d922fdcd351e0cc00d71a4c1a99f567600d349830313a906300cf0cc37e450c606⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨451,69668,0xd789a18f16a45b700d78f5da6cc60da200d79321da50d429c00d5be4a492ae730f00d5e6d428feb441400d5fded54d2f983200cf4e3936c3e76d500d1e9208f5d36dde00d34bf36220e06bb00dd45a0f76262bb600d91c29e3c618ece00dd29496de1464a700d7fe1694bc963aa00dbf4e515a875f9600d795b2c1b357ef100db70a26b5eeafed00d7064acf129f7f000d98945941982dce00d3816eaf4a05b2100d3141aa6e1c940500c9384caffdb45b000d78a6be49ba076300d79027fc515cf4d00d793ec2fd5d044700d5bf743652a89fb00d5e7fe162675b0100d5ff1741fabaf1f00cf533030787471b00d1eb9c0c377d60100d34d31208e03ace00dba866ce11aee6e00d91caa41c4ef9c300db84be56b6ad23b00d7ff0407979e83800db488f5c5a32f0200d7967d17385409c00d9e5f13306d7fb000d706dfc5a68036600d90437c840a80c400d382ac6db728f3400d1547e7a84f6fab00c93f7c8f4f8ca05⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨565,77419,0xd5640103b44c72a00d569a63070711470000000000000000000d35bf1c5383697f00d37b5aee78c96ad0000000000000000000cbdc87537e0931200cf282dbb4311cbd00db8cc8db744d69400d74d70903772c2600db43fe63daba71000d70a18792a70f0500d9dfe43151fbde400d56d8b1207dae2f00d93208d343442c800d39007bb31a2f3d00d71299aabb971e700cfb8e0bf5337ba200cdad61e9986992a00c5644c88f2b70950000000000000000000d56581196c1494d00d56b289d106416b0000000000000000000d35db219c3b591b00d37d273448baf1c0000000000000000000cbe46381583ecb800cf2a86a5932ca8800db0471419727fb500d74eb072ca2592900d9ab218babc0b3900d70b20e0c26704400d93d636b001f01b00d56f0f16afceba400d796e3f89cd6b5000d391db9509d5c3800d56ecd15ae0f62200cfbb758f6a2261500cd1fef79c5973fd00c54723611c1293d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨579,82856,0xd310295fe99507c000000000000000000000000000000000000cfe698a4d6d34e0000000000000000000000000000000000000c980d8dd30fcb0800d96ef01dac1d32600d52c8d7c70a1a1000d916defb2feebcd00d3bc8a6ee729c6e00d77ae36577ff11d00d3141657de48e2a00d5b2f724c34a35700d1076ca163ab8e400d34df6690d6056c00cb9ea371fefab7500c9eb4d13f93412d00c13d0d32e0473c5000000000000000000000000000000000000d311de967db9972000000000000000000000000000000000000cfe9d0b05805788000000000000000000000000000000000000c9823f6dbf927e200d7e3fb83aa5e40c00d52e4f1639e6f3400d7719ece474f8cf00d3bf34818db1de900d5f80b93aa0170e00d315cf0bf4f052000d5231abc8b3dda800d10918580d3513100d1c23072ee55efb00cba023fb29012ba00c94cf5c48a21ea300c12cb9d9aeb85f6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨651,87086,0xd57853346cc3df300d1cc500d08a783100d510520eaecd1d100d140b6dc6aa549d00d359ec0f48c284700cf6cd3b0f3aa4f400d16a72a1263fa2500cd2d22b98a6979100cdd8aaeaeed91d700c72b3176f36573c00c53dd8c446da67400bbc1ea8bb8bcb0f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨538,90998,0xcb8aa9aeefc934f00cb979296b3f0ab600cba00d27ee51ec700c7d0f046269392a00c9130d3e9c51f2900c92b508c0430c8e46bf8a6cf8484a07100c3060a9ff817bbc00c362a8ac9a6577b00d38400acade9f5d00cf32362449c7ab200d309979a197be9100cd936effd2bc5c500d13935a6c3b973900cba5d3f2ede3ff600cf264745250482900c93ab60446016de00cb3a1dc0b3ff33500c39b576bf8ae19e00c18b6eebef2523100b91cd65346b91d500cb8e0e2a6a521b700cb9af7122e7991f00cba371a368dad2f00c7d6f90aac2db1b00c91611a0df1f02000c92e54ee46fdd8546bfa8dd13571dd0700c30b16ede306b9200c367b4fa855475300d36fd1bfb957ded00cf3459b6f611a5600d1fad7de2110aac00cd96559831937a000d12c8e9862e88b700cba9386e686ce5d00cf1db37b8d78a2400c93dba6688ce7d700cb3a6a6b36a9aaa00c3a063b9e39d17600c18601cc54fbaac00b9261de64b94e81⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨591,94097,0xc7b7d99aec819c400c7c5e6c9375e5510000000000000000000c5085307a8bd06200c5375e01243266c0000000000000000000bd296ca2020d8dd00bf4cacf6d94577500cfd308641a24c8300cb6b8a0a51f445800cf34fc52ffec65300c9ce0e8ddb6048b00cd5f7cc58e597a100c7cfb0dea24847b00cb44927e25e8b3900c556c78deb4a98000c77a962a2c045c300bfe69222c5417ac00bddf68bb74c707800b5531b7623731870000000000000000000c7bfb2924d96eb700c7cdd3d5fe98f8b0000000000000000000c50edea193f70c800c53e278730a82910000000000000000000bd44be1c04f0f9b00bf597ce7b987f0400cfbbca5e13c619c00cb70e878f1988a700cf27966e51d385700c9d531d7f4991c400cd51f37336c6f7f00c7d7ab9a367e33000cb3af9e95accde100c55db85f2932a8900c775ddceab5c9c400bff455b00d4e0f500bdd8e062faecb4f00b561743cebd3a0f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨642,95616,0xc3f0d544759c413000000000000000000000000000000000000c145b6c11ce7b2f000000000000000000000000000000000000b9dc87bb7cd85d200cd088d8dafcc96500c7991b5b1e1684d00cb59058b2fed25b00c700641da3458fe00c984145e61b205000c3fd583f352a88b00c76661bd345d6f200c174ef6f7018e4700c3acbbb1e0aef9900bbd9dc41175772100bb0d8897e440b0b00b14ddaed9e9beb9000000000000000000000000000000000000c5049145ac16016000000000000000000000000000000000000c15aed05c04ad35000000000000000000000000000000000000bb19e6354d8af3900cfb954a42d153bc00c7a9e4c254bd2a300cf1fc8e7c0d1c6600c70b5e1df09868800cd43b31d596d04d00c50ae69390c87df00cb2aedb659158f000c18aa767650971000c7659beeb670f2900bd038e93e395e6f00bdc1a3ade3362ac00b18e03a066f6889⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1495,96270,0xcbe825c9c7df20f00c3e37b988ff85fe00cb3c13da12c01ce00c32e189ef74cd4600c9601bd75893e1800c12b53df194925d00c73ee09eec9a00900bdaaaf0e2c66abc00c368710e2a2a52000b7d59ee80b7d2c200b9b6cf759af8d3c00ad8e1337dd83ad2⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨872,115138,0xbf15395097c49fb00bf202ab1334c64900bf275a8e854f6a400bb091dda4a627f600bb3a0e906d0fcbd00bb55f140c6abd0546b1c857ffd78590500b509ed4c192708300b56681def82b0ed00c9280c74915a45800c3682fb4a48de3500c74060f8330826100c174f6fdd3f23c000c526c7a158663fd00bf2c400b4a7ca2200c1b5b07a5ac341f00bb67a33581563f500bd89bda03653ca500b59f2ad1c02adbb00b3dc8f027eea9f600a9ef6b67b421ef6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨300,112701,0xbb219dfa4ee9c8f00bb2c33d4ff22e9a0000000000000000000b729c7d7414ce2800b75fae97719e5910000000000000000000af317253b97944a00b147fd448a52ebf00c522324bf2b264d00bf5d109aeab171400c340c381c61372c00bd71caa11a5242500c12fae18dfb833200bb3398f408cbbab00bdd91d83c3bd14700b783adf187c053300b9de39c00a0329f00b1e29340b9463f100affe69500095b9d00a70b821bd832ae6⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,111160,0xb73e4f678448f9e000000000000000000000000000000000000b36a7033968cd90000000000000000000000000000000000000abcbf1cb609b6a300c1280636ff55eab00bb63a17c098ce4d00bf4c4c240fb252200b97f746b7c8ce8400bd418189239d05e00b74713f919f858700bb0138ac6e21bc500b3a04928dadee5300b70c698bcd5061d00adc882b2ae8216d00ad1513c76004a5400a1f70efea8a56e8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨360,110449,0xbd3a265541bbee200b77777678ee27a900bb62a2ef60232df00b597102ac0158a900b9582227c944e9500b35aef34dbcf04900b70fcd89711f97f00afa2b0a98e1d6a800b30ac615ca92d7500a959297128c2e7300a909a5fdcb61b56009d90cbfd5cee07b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,111178,0xaf4a4c8d5ae1b4900af56935f48ef47400af5ea37c8c4e1e300ab3b78826ae39cf00ab76ad1637f513900ab9869190887c9446a1b8f32ba999b4500a528702059f1bb700a593490954e4c8d00b9523c5b3d725c200b38fad05cbdcb3400b779ed8f22271eb00b1ab8e3fe77886600b567301775565bc00af6421c0f719ab500b30ff975eeceb3300abadd133607248300addf89a808752dc00a5d4ad3ebcbce0400a3e79fb77a66b74009b00741dc1e7972⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨283,112096,0xab5d44fe2d6bafb00ab69974ebb3562d0000000000000000000a75e4543a2804fb00a79f0e72f830eaa00000000000000000009f4933e5180c0a800a170896287f30b500b565b804947bde600afa1eba2b41b7aa00b38cf69247ef49800adbc710c8485b8a00b178bab2cd0853600ab7230f477bd1f800af23178b6af11c700a7ca56479e1679100ab1d7ca6815e7b000a3107c50475e65800a122d6866dae3f500972b12656096258⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨304,112254,0xa77f628d0d34efd000000000000000000000000000000000000a3a7e6b3d81d9ab0000000000000000000000000000000000009bff75f516334c800b17b187e7e34ea900abb7a44859683b400afa4e7edf4519a400a9d4972748792f700ad91e094e42cbf000a789c8457b8422900ab3b2fa34e1d00e00a3e83bc86ecfb0700a73f3b5a4b10045009f026d657cee136009d46feadfbd8e1700931d7d04f142fbd⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨331,112353,0xad970fd4360b81b00a7d47c5b89a668b00abc365b5cef42fe00a5f2a462129409100a9ad848c93063ac00a3a02e5727095b200a74b87bc83c4acf009fe8fc6c2d2a1e300a33ce53d1d5b7550099856e3c0b10be700993c45d4caddce2008dc855d9670a53a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,113392,0x9f8ae7446c94c9c009f99a16176279ee009fa34d7bbe65d49009b70574e774f075009bb57c989fc19d4009bdce28caf79336469302620ee56ea2900955347ea2d34dbb0095cbd4f893b35b400a9b682aa9f075ad00a3f2c5c25c30a8000a7e03c0c762625600a3055ff7d2ba39400a5bed5e0fcf499a009fa9e46f7f48acc00a34aaf2c5cb5b72009bf5e2bbe0544ff009f1c5e3a29786cb00970ace18ddf7072009524ec3fb620549008b2b98d1ebdf4c3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨247,114359,0x9ba100d014b863a009bafc0e3b2bf55b00000000000000000009799b535b5525b00097e55d000f63bd900000000000000000008f86c29866e2acd0091aaaa10386506100a5ce292a5a9710c00a104104809b43b500a3f6aa0fe0e5ed6009f0f011ffac8e4100a1d34a827d0c7a1009bba0ca50667ede009f618a9870c5a2400990bf3ea952d966009b53a2e0a7e699c009339517eeb066a600916152ad9264a410087613eba52c611b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨269,114439,0x97c9e93e8b6040800000000000000000000000000000000000093f1c29486df03b0000000000000000000000000000000000008d312622b99511000a1e7f1d58a34981009d10debbf7b737a00a109ba5ac23f4eb009b1d49124b6073a009df1bf42a6b05bd0097d6572462d329a009b7f1ea2a9c0d5b00951e75c1bae57af00977dcbd3d8a78f4008f2d775b4ccb176008d8fd68033bea7100835556824f85a10⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114409,0x9f05474874eeafd00992261ca4c4fdaf009d1c97c4a751fb400972f9d989f6a0b1009b0a1d4492c78940093f249259dd1b980097944ae561c0114009120d3e1399f62a00937e531d157efb70089d20e0a66640c10089765629e35df12007f064b5e19a1c4a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115050,0x8fe1063a227f7f8008ff1e7a5404c80f008ffd2b8afc9470b008bc8b73ac107ad2008d0bc02545e1322008d220523a7ec9fc008356f5503fc31190085b8004ce094c3b00871f448829f4475009b16cb98551067b0095352271bfa678600992d0d3c0de2acb00933f86b266d1e12009714e9ba7f94ebb00910250acd02758700939681ac18833b3008d3003efc71d9a1008f6064e03f45b68008749ee7ad859a1d008555527b038e5d3007b71aa98f0c8874⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115366,0x8bf3118051a965a008d022e55cd23fc6000000000000000000087eba09f7356c5600892212a07ffbc8700000000000000000007f6f3eebc0b57070081f0074d785478b00971d14e3b1bdbca00913b3a8c299e4bf0095331648f1d5304008f456ee59e9466e00931b6254117643d008d0821dfbbeef05008faa543608d96b500893f25ec3c5fe5b008b982a32c531eab00836e080facc060f008104fa2a65250a1007183bc24417f151⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115080,0x890546e45a5075f000000000000000000000000000000000000851428d838042d80000000000000000000000000000000000007b7fadbbe01126400931e8a22a57c1db008d3cc7b2c90186d009135b4cc37e950f008b48985cb71b92b008f1fbb41611d96a00890c72e0e5044bd008bb59307a82fed600854038cc12648320087a58a16126502a007f26150a696af990077419bc9c144f7800695ff4c541e86dc⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115067,0x8f20e6c238db3ad00893f649361eca21008d37b02d520e8d600874a3631a32b486008b1f06c80cc9b220085092e90b93c0110087a68982c13b04800811fd61c6eaf4fc008369a43ee0831d50077bf8514dde362b006d6c6f0d9f9216200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116544,0x7fb0713f781cc95007fc8f6cb3db599a007fd6d9292ae0b1d007b33535b9cd6d0f007b9565389f2bed9007bc5ad4ef3fd5a9006f147cb2ee6e9b50073521a298b50eb70073ceda57389f0ef008b1d9ee5cc1508300853a0adfef057f100892e4e03037f5c500833ca4072f8c1be00870af66ded04058007fe04f08c89690e008367a0682cb46a1007be42dd0ea3a471007dd2c046c774fb500750c4d66fd0cb3c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118854,0x7b7f8ded0972a99007b94261358b9017000000000000000000077037fa58f0ba6100775f0e24e533fc0000000000000000000069a0860be65f23a006f5ca3f2b6448f800870afb282553eec008123102530d7d4d0085147b4ddffbcc3007f1e51cf44ce9ad0081dae605d9a6981007ba1cad5a218c50007f39f97b068015a00779771d862798600079be946a2d388f4007114aa3db4c3c960000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120587,0x77570407577b1fa00000000000000000000000000000000000071ff121c6b38afa00000000000000000000000000000000000065ad81929bbea210081ddb17290be883007d02bf63e7be5f6007fe7729364b0b3a0079f5193218d8d64007d9bf4affb82cd5007766051e4c3ad5e007b0e4414ef9272b00734f909b3e17f3400759727633bc9e51006ba0caa7aaaddf40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121839,0x7d9f127d79feb580077bf9d4ea5b01e5007ba2b009a0933a10075abc26dca163a500795bd37eed26991007329a3a1546af580075ba66db1fda3d9006deca344723d9d6007139b35d9182625006300bb7c670ee910000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 12854902706052339364508444995993517552550544205834699771690762

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
