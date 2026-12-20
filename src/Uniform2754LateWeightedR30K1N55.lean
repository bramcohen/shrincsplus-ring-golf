import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,55,30⟩
def factors := Factors.ofNum 4294 5322 4478

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34e4a9da399cda00d34e4a9da399cda0000000000000000000d54e4a9da399cda00d54e4a9da399cda0000000000000000000d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨64,65538,0xd5cd98b9af12551000000000000000000000000000000000000d72c7cb186c7a85000000000000000000000000000000000000d75d71755a5943400d90c825c91b768400d504f085f8254f800d9666289157e41f00d55c6bb55a846bd00d9ddc4f25f6b90800d5ce1a6f8c4878300db3d7e1759aca4b00d72e1f891c657c600db9d9746275b50800d76991768672d3600dbb52c27f1eefaf00d1a06c4f2719020000000000000000000000000000000000000d727d7008048e2f000000000000000000000000000000000000d780eff4df00b0b000000000000000000000000000000000000d7be941a8e55ff000d57ca0c51afb2c200d54eac341f6863300d5fbfcf4ff845e100d5bec3dcd30776b00d7527514f2c6e5900d7282b44f68f1ea00d7c138c60e41b4e00d783102a3bc6e2600d922a2bbe9d96ba00d7ce55301442b5e00d91f0a08e5a3c7100d1cc0832d0aea98⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨172,65538,0xd7a289950d2058000d759a7de63bdd7900d7c6db9e8e3926500d7749b98302097100d7dac62208254ed00d7799aef83b07f600d7cae84e9c1855100d75333fc982683a00d7628404e92b4e500d5695cfae3f285c00d337680eb6ca56c00cf3274949e2ad0a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69207,0xd5e3a266bbaff7700d5ea50bb70e541a00d5eeb407525b76600d51f876275ad3cc00d53782f56c8411100d5452d3448d729400cf30d66052bc7fa00d166858296f098200d1d66251e8a101e00db83bebb33ba8b200d753038c9b6228000db650e3aa33bbd900d7334a5cce2a72100db3113f3daf1e8b00d5f1b152aaed9f100d9cc9b61798a06c00d54dd910bf6813d00d904730b9a326fc00d30d6c2498b9bc400d328a66ce79415300c93041decd7fc8800d5e10cb8c9e15f000d5e7bb0d7f16a9400d5ec1e59608cde000d51d973052e9b5900d53592c349c089d00d5433d022613a2100cf28106e31dcddb00d16222898680c7200d1d1ff58d83130f00d918e8c5e5ba9ad00d75160e0bf7c4e200d903784e5156f4700d731c7e9f47694b00d7bcaf59d3fce2f00d5ef1ba4b91f06b00d75113e8498feec00d54be8de9ca48ca00d57de682de3c26a00d30b3aa81081d3b00cf921e33731cfa900c91f29f8035cc6a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨586,76579,0xd3d19b5fbcc62ab00d3d87929c79fc4f0000000000000000000d1dfe3678d7fcb600d303780cf1ce1340000000000000000000cbb2177b67b729e00cdc9aea3d98626100d9efb31380dd78900d5a21d604c04d4700d99a3ba20d0cdf900d552c10ebd1d29300d935e9678daf89d00d3dd350e145e16300d797722e2ab1c8700d3104c5395f850500d581c304701634d00cf45bd42ca0220a00cd99347cd68bbd600c561dccf7d0a8220000000000000000000d3cbe7bed73900d00d3d2bde251709070000000000000000000d1d7fedb8d6c2e000d1fee3c624811c10000000000000000000cb930cdfb84421500cdb8cf70f403a3500d7699a09f5fcefb00d59dd18d5edbb0c00d72c6fe46eefd3f00d54f18d0f53b73e00d5c74f56d5c207600d3d7749042bd87100d52cac7bc9a87f200d30c398a97ace5500d31d9f7ee62673800cf3ce3d0f63d90c00cb24765fe46ecfa00c523c9d530255d6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨479,81871,0xd178dfef1d83da1000000000000000000000000000000000000cf61b90f6b06b64000000000000000000000000000000000000c964ef0221bf48100d7e425fe138150800d38e5e04d91951d00d7757218453f0bb00d32b82b9c7771f200d7030770e5a11ed00d17de805bc6aad400d53258234baa77700cf7bf28bac8612200d1efc060d8766dd00cb4ead3147f365f00c9e2fe1e0ba0ace00c153d809f6069b7000000000000000000000000000000000000d170687c8ccf6eb000000000000000000000000000000000000cf56b61b28ce39a000000000000000000000000000000000000c93f559b2a8617800d562ccd6e266ca500d38762e6483a2aa00d512ef858ddeda400d325cdbb7ce89e200d37eb9d9b2cb6cd00d175638ea370c0100d1c7379b5cb6f2400cf70adea592530700cf727c850d0a48300cb39a6db7146fa300c75c9577dc73c6a00c116c832e2e5857⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨463,86131,0xd3232c2aa6200e400d136aeec778c19800d1abaff82120c0d00cfb6e51c70fdfd600d1158e1f49dc5df00cdfe3495fcd932600cf2c70456cfae6900cbb527e3bbf1ed400cba29aad181bfc500c5f43ad02273ceb00c379b878acb26de00bbb0e7fe1838069⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨321,90030,0xcb2298b7d22652600cb2b9fa67af3ae100cb318d678f0283700c76b63c1e365cb500c7a934cb45efe1d00c7cc6daf1c6a0a16cbf6ef3783005a7800c1c92caa2b8524f00c3320316ab3a8a500d310d46d1adb36000cdb05a7cdd8407f00d17a31e0d91dc6b00cd20e2883c7b31d00cfc66d48dad715200cb359770b7df18600cdb7f31b0810f7300c7e2c77aa54b18200c9f862f894e4f8600c361658e6978fab00c182af507bbea6500b93026d50aca35600cb234ed7b7a979800cb2c55c66076d5400cb3243877485aa900c76cafe8cd98d9400c7aa80f23022efc00c7cdb9d6069d1816cbf765f7a254cb4600c1cb95504f1586b00c3333769bd02bb400d1643504ef9f22500cdb13d909749c9d00cff0de9e233983200cd217cd765bc8aa00cf2c1efabf24ec700cb364d909d623f800cd25b6264950f3700c7e413a18f7e26100c9599988627766800c36299e17b412b900c105a17138f022c00b93352490735bdd⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨437,92992,0xc755b48d76e3a1500c75fde7935c8f7e0000000000000000000c3b874706ae95f600c3fed301fdbbc080000000000000000000bd2c7f899b9cf8a00bf32393b5fca66400cf57e98998c289600cb0cec25e564dd500cdcd89a34db8f7200c95b6c604d0929300cd0c4b7604ebc5600c766f1d8c61c16d00cb005444854afde00c516df2fa3dcaf600c73f684571f9aef00bfb4abc245004ad00bf03df9ef1c479e00b58575e37c699ad0000000000000000000c757373c9e5822e00c761655e89d34140000000000000000000c3ba982afa863f400c50088aec2bb5d30000000000000000000bd2d4fbecdf141500bf337a99af805b700cdc20aa04fd25d000cb0e0b53f1e946300cd2feb94e074a4600c95ce1037b22dd800cb63023683644ec00c7687b9ca7acefe00c9560b81ab49fdb00c51806d04eaaade00c5b0778149b4ffe00bfb6273fcb8d83c00bd61f0f8b4b813500b57e307e3c212d9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨452,94325,0xc397c5ee2e4aa1d000000000000000000000000000000000000c11dae2e74978b3000000000000000000000000000000000000b9f75ec0d564a3f00cb99c2c901aab9d00c73e85dd7399dc000cb0f8aa8a9703aa00c596b91db18cec800c938f11256abdc900c3a131b522aefec00c72b873683516af00c142251818fc6dc00c37d115c02f5d5400bbc7fd9f93d4b0a00bb3be57d01c123500b1b7a552449a9fa000000000000000000000000000000000000c3a18ea73aa7e57000000000000000000000000000000000000c1260f8fa2d0b4b000000000000000000000000000000000000bb0b816fe1b277700cdd715bfb6ba96b00c745789f6aec1e600cd382e19074bd6700c59fa6b113ef7f900cb67c6a6654474f00c3ab023212b8aa900c9585ae2dbd88a400c14a9df715f10f600c5b6190518273fa00bbd8d87157e2dbe00bd6b2c4547145af00b1b59d77f93d032⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1007,94844,0xcb131625ca0d1db00c3827497130745900c96a87a0b3cb29900c1eb5c617b75b2a00c79e7d4b1b37a7c00bff4fb1231cfb6700c585ff74b8eaee600bd76900684508ab00c1d7ffbd3d5977d00b7c8887c9f528c500b982f8acedaa4ff00ade48037fd3cb5c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨581,100975,0xbd34217316aa0c000bd3e57d5874ebf300bd450ce3179217100b96763a0befeffb00b9a1995ed6a780000b9c2c42e18cce006cb1bf243a0aa18a100b3cd6a134f39ef400b530c8d3c00741e00c5ad79d01f8fdfc00c123eeff81adb7700c5096e63c50076600bf5b17e9db2139600c31b7bd3248867200bd499eb42aa1d1700bfee868baf728bc00b9d7d024b41ba6a00bd100b060bd8f0000b55e1ed2f8f2c1400b3f5bc3c669a21700ab5eeb30accf884⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨304,102110,0xb96d6012b65106600b978658f27de8c60000000000000000000b5c447c08f2581000b703f62797d55260000000000000000000af52211e598bb4900b137aefb857dae000c3008663b6e7fb600bd564a03e49c27d00c13a2a71aab079c00bb93e3d88782b2600bf4edc5ab2dee0500b980139a53d8f4d00bd29fcd7fc5cd4700b71a7d739d545e000b96698a43a48ee400b1b6c0eb2e6b63e00b13df13dc92d0d000a79d916b0969e7a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨361,102257,0xb5c0279f1b4894d000000000000000000000000000000000000b32d52e2bbd3874000000000000000000000000000000000000ad1204d3c7a86a300bf312c449a38eee00b993fc08ec0b89100bd75f894bb98ce700b7ddcfe563abffa00bb90eedbb259e5100b5ca4a1621a11a800b9690213f4311bc00b3511c3c238fde800b5b895d35a32d4600add2cd758ec2e3200ad70bc323de590c00a3b9f3954571a1c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨447,102429,0xbb70b371a77fd6800b5e385b85f3521500b9c2c230192998d00b51d291fb6ed3a800b7e0b348ad4adc800b30f1de0b84544e00b5a90951a0d212700af7c6e9236c45b000b1ea1e237a3f00900a9b507e7377dfd300a98aec73e2cc4b5009f9e3e1e2db6e97⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨315,103526,0xaf237f98e8db4bd00af2d179903c554400af3364a0e7bd2b800ab4c5c64a679a5100ab822806709a0fb00aba0cee9c63418e6ca3743e7183b847f00a59ae3c3bfa30db00a711167d8e888f700b7bfb8037df0fe400b3212843fe216f700b70dfc0730257e300b14f9d24f87944400b519b0daa14a0a300af37af935c9f5ef00b1e07472700e09d00abb4424456781ef00af022162baaef6700a73a7c6614ba14d00a5bab574d980d35009d20cdaee4cc377⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨278,104438,0xab59bb9056a1ca400ab64222a678eb800000000000000000000a7a1f3a570c6c5500a7e07b9dc91258c0000000000000000000a12d972df8c22e100a316e8bb661df3300b5091cb4b42413300af529e36d102cb200b33d8047b0b8a8f00ad86be69ffcf47500b14af34a6d4fcad00ab6b614f59e23ae00af1fde2832834d700a905113498a67e400ab51c530208bec900a389f51340b4b9000a3228a1907418b400996af158fb7d28b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨328,104530,0xa7a7ed986bf8669000000000000000000000000000000000000a5166f5496b6bc40000000000000000000000000000000000009def87123d6c3cc00b13b05c1cf4090300ab8f88b2d95f55e00af79a53a8fcc5ad00a9ce3c0fe94bdd500ad8bf645368bf1100a7b181b89b2054b00ab5c796086b1b8a00a5378363ff1caa700a79f1eb12d61f43009fa4bce89a4d8c8009f5bd8746521e2a00958f3e0064e353b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨416,104671,0xad7c0d006209fe400a7ddf5d1a29b9ed00abc6b2be511e38100a713d4f0f0518de00a9da74f60e893d900a500943f36f37be00a79a6ddb7b42b2000a1604ea7122afd200a3cf4e506baf8e7009b8f0d7cf8da00e009b7777d9922296800917f49876115f39⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,105723,0xa114d4d106ac47d00a11de91f81b5dd400a123dfa940bd44a009d36882b1d89f9d009d6859afeb7560b009d84bc77db155a76c955eb7fb38f1d2600977cea88f4a5aca0097f8721bdcca3d400a9cd50550b2d97e00a51e04109b4f5cf00a91074d016881fc00a34525550d553df00a7167fdb48da3af00a127efae6a33d3c00a3d1cc0c7949cdb009d96bfb4f317913009fecbf8b75f673c00992205ffe6ad14c0097adb6dbebb3718008f0fe6e703e6987⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨253,106544,0x9d4a3024d42aec4009d540dad4b21ae900000000000000000009989faa6eab76f80099c41b7413b7b060000000000000000000931fecec4fc9124009505f4fb5b485e700a71175b7bba466300a14fac2f262bacd00a541230bf4f3b3f009f7be386359688e00a3487a3e00df80c009d5aed3b50b58e500a118c6e3641ee5c0099ead1acbc5526d009d450dfa0d9fc6600956f8c3bede142200951d2aad98f41b5008b5a14c4ccb4df8⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨300,106519,0x9997b4783cf5c150000000000000000000000000000000000009708b9f8a67b0f40000000000000000000000000000000000008fdd339b4bfb67400a345ed00d8832f6009d8dad44ba9178400a17f95edb5fbf04009bc3d0df51ed83e009f8b3ffd6dad5630099a0d37354ca2b6009d566f477a45c5f0097279d4d66fd8f900999358162859f5200918ede82fd664c7009159a507324735a008782823daffedfc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106550,0x9f8aeeacbbb4b770099de59b4c1597c0009dd065880b4b70d00990f6b58a724bb2009bdcddf2a65079d0095f184893350b2d009996d8c066f25700093521e53c9bd1380095c79e4b9d97b3b008d82775a0a426d9008d79764a8b0479c00835cd5d4ffd0736⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107197,0x9311b4afe9aaf3900931a2210e8d700900931fc1cad214664008f37b8b33a40269008f65d63d2a927c2008f7fe8276be4e8100875d43fb5241ef900898d4c8f06a31790089fcdbd71dbe180009bdb7bfba4c312b00971f41047dbc0fd009b1522b5b599f4800954261de8673d360099185b0fac609840093237b395c07de00095d193b1d2e79d3008f904a6297678870091ef440cc3b97e5008b21ceb77985e6400898dc7719b4e1b3007ffe79551463b22⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107441,0x8f3d75a9401258f008f46d7fa83b8e2200000000000000000008b78c426dbf752a008baff6c7ec6e05f000000000000000000083a28e874164c3e0085dd988b2adb60100990fcfb42906ed800934792736ed72f000973c25af74d038e00916f469c3bf1aa1009540cfd4812ccad008f4d4869d32dad600931030a79d10565008bd421043e3e997008f38009df3f9b53008753992c820b83f0085598c0063712a90077b219e886139cb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107212,0x8b6be9d64b5ac4e00000000000000000000000000000000000087c4f356bdae07b0000000000000000000000000000000000007fc79c49bb2cb4300952e298d3fb401b008f6c0a05a9c090c0093605be97882109008d9996b47875e59009166ea210a02578008b746336cd61928008f313a188dceecb0087ff4479dd6c78d008b559f289afd06e008320c4d9dde0d0f007d455422efbfe3200710fed787117711⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107492,0x914f137f748164a008b933988ce47907008f847aaa85ac5fc0089c1fe059cecb2b008d8577234abc0a900878e92f62ed5e04008b3ceba91f68f8e0083ee45682bc514e008734c1830fb2f47007d0b290b31067ca0075064601aac8ad000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109362,0x835dd9b037f2b390083704754d5ae26b00837ab679e68933a007f1b3bc1ac3d76d007f6f6f95e563121007f98e3ec9f56e7800734a1d4cdf5091b007793ae2deefcd45007914505824ed4ff008d67c5a5b3ef5b50087adce4c073b3f0008b971857605cbc00085d127b5139d027008984dc89f039b3b008381d28a405ebd400871fb6fe7e1fd7f007fb31449e7c81e10081b0df8184419780079405799bf35e6f0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112018,0x7f47fd43435c67e007f581d7b6c53cc400000000000000000007b0156e7ebfa058007b5191a9cc169d300000000000000000006df14ff9c0a24440073a0433a15f519c00896811cbbb1ba290083a9c704accd1e500878cc0fb616d0cf0081bf4371e2301a500856e8005ffd69ab007f62cf88b1bd715008308c07e4b26376007b8301fec9e4334007db234599c2705f00754a53acfaadc300000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113922,0x7b34fb6998ccda6000000000000000000000000000000000000770a770420f14120000000000000000000000000000000000006b006810e0d7ee4008555a7bc724d27e007f9113048d0ba7c00837221be46e10c5007d9dd7c157f379200814fd83523e079a007b4138fe78a9908007de0d364b4a94fc0077522ce033fc26b00799adf064219f71006ff1a1e42e8a6ba0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115207,0x8139aa3e555926a007b6e6c3665dda8a007f4f9bcc0f9b394007974cf88d957b89007d2afbd9a4de177007719952f3d8433400799d9f5736ce55e0073078f89e2734d200754438975e419c900673287311fc898f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 131579662511463892229444500238449593610975225598132986835168576

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
