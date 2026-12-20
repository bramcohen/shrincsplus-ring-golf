import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,32,29⟩
def factors := Factors.ofNum 5351 10066 6042

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d53c237305be85d000000000000000000000000000000000000d73c237305be85d000000000000000000000000000000000000d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨571,65538,0xd75dfe7188e307600d735990e0414fa500d7d31c446f77e3100d79d4903d3373ca00d937208ad4baa0e00d911daddd0450a300d99c750f84a31a600d96553f9495e4f700db09ab17dba030a00d9a7da9fc5120c800d9fe9ad2d9da42100d1d47826b12c400⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨404,65538,0xd94f2272a589df200d9518ea635123f900d95325fad3bddbd00d91321a51ae10db00d91fc37675a97cc00d926f60c493809b00d30e8a989d5da2f00d57903d89b9ed5a00d5fc38d707f3e4f00dd5752c2b24a05000d93b5a38bbf996f00dd734858aff6bf200d95293c94a2587600dd802c7e15ad00c00d9543b7dca3069200dd6c9519b4d428d00d92b874959bf07900dd0cfda58190efd00d72642cab8194d700d5df67ecf20c2f500cd2ee0212aa89a400d9505988ba8e05100d952c5bc4a1665700d9545d10e8c201b00d9144dcf1bfd41400d920efa076c5b0500d92822364a543d400d315a879175733100d57c92c8d89b9da00d5ffc7c744f0ad000dbd1e3dbf02ed8a00d93c622ec9993ea00dbf895becfb533000d953b92fd2e852d00dd0584b495736dc00d9557293df348f100dbf1d37e1db2a0200d92cb3735adb3b200db6f3cbfef03acc00d7280a42d697b1600d535a483a07861b00cd36786d09c813f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨338,69761,0xd7a08ba9fbb610900d7a4e1f585e881c0000000000000000000d5ed1cce2663d9600d705cc5a17cea520000000000000000000cfa287ff1b807b600d1de1d63b2e714300dd554cf8780a48600d929edc80ddfb3d00dd37418009af0da00d90b11197bf7ff600dd05cc3caecb8c900d7a7db96cb9aeb300db801b156b6823700d70fb3a57d373da00d9925628ce4d90e00d35c9c95b6361f500d195afbb1732be200c92cea5c8dc082d0000000000000000000d7a3bd03b872fd100d7a816e8129d9880000000000000000000d5f143fb12dc7f900d707ebf8c8f70050000000000000000000cfa8fdc9010cd4400d1e270de48b801800dbd3ecb8b54d3f100d92c030caf267cb00dbac28998eae2fb00d90cffabb52f27800db6950f2554c2ca00d7ab12fcb03305200db0a5b2ab544c2300d711dae6c8e5c8400d917e19b6ef09e200d35f1c2f2c12ecd00d113269498f284400c91d84e876fa2a4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨320,77768,0xd57050cbcc45d42000000000000000000000000000000000000d36f931af8fc91d000000000000000000000000000000000000cd5bba9d6da25f400db9e1cdbee2e67400d75bb0b79239cf900db501fa8da9b1c600d7136f364b3430100d9ec20e65f1f33d00d5747556fa4ab6a00d93249dc6ed7ed600d3870f8bc7a74f900d701cc65d18a37f00cf5941bff461c0000cdb7de7273d3abc00c51835be1ef13e3000000000000000000000000000000000000d5742f365799b25000000000000000000000000000000000000d373192f5ac3d46000000000000000000000000000000000000cd5bb1bdf9c597e00db1dfe4faa71f1e00d75f5d0029efcf100d9d2599e62a143a00d7165a407e0acba00d956b4b656bd58e00d5785ae8b3c610700d7ad2cb3e64d54400d38ab94ec6fe41a00d56b5a3ea4a661100cf5a298a55ca57f00cd302cf2a923bfa00c50ba77a7e673e1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨506,83820,0xd9014f89b93dfc300d531ec8bcae446200d78388dffee1c2300d3bc8e1101f832100d7020405127594200d30ac8414a04f4400d51d4f0aa11407600cfd782459fbf27b00d18e91415b15ad500cb0aca8487b1dc400c91f2f57ca93a1d00bf978edb09ee3a3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨562,88769,0xcf2fd74449abb4100cf394800820619400cf3f7b3e9b9b9bd00cb7970bea66d3d200cbbc1d5c98e5a3500cbe21ad3a933e6a3ec33c21cbe93f78d00c5c394c49da61c900c73460ac7e170d900d713eda3e1105df00d1b7efae727ac6500d583c4022ec739a00d12a1a07dd2031800d3d83d2b9335a8c00cf43b49f4f0890500d1cd6cc0aea1fc900cbfa364219f820d00cf05d26c9d8c29b00c766ebee5cecf7400c544369f260138500bbceaf15432d01800cf3267415b02ebb00cf3bd7fd935d50e00cf420b3bacf2d3600cb7e3bcb3062c7f00cbc0e86922db2e300cbe6e5e0332971a3ec357998dd35b9bb00c5cc810d03d009700c738d6d0b12c03e00d70e98741ac8b5400d1baf18fca2480d00d57ea74de806c6900d12c359f33c9d8900d3d49123e08ad2c00cf46449c605fc7e00d1cee1fcd67af6800cbff014ea3edabc00cf0de4e1894121700c76b62129001eda00c54792f1786943500bbe37428195f97b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨630,92481,0xcb5d31792aea89300cb67d229bc4b8a40000000000000000000c7b5931d03935ac00c90027cecfbdd900000000000000000000bfd144b4f73104c00c31694204c432cb00d35dfc32194084400cf1265b7a05f46600d1d7bbd67261a9400cd63dde4d03eba300d112a690afc389600cb6f383983464fa00cf04ff9795ba86f00c91916fa65f9f6200cb3cd536fd51b6800c39e52bef58350f00c1756e0899f22a700b9095503dca8fa60000000000000000000cb635f2b6c9b88f00cb6e0f076e91b870000000000000000000c7c05bed4416cc100c905bd66b1e75190000000000000000000c101ed24f13997400c321ecb8a68802b00d358379b26a6d8000cf1663cfbb504bd00d1d2fb724b4330600cd694e7156a222900d11135c2b56ba5a00cb757f6cf87ed6b00cf05e995c55eefa00c91ecbc88f3e3d500cb42f9e314306eb00c3aa82a51bcae3c00c17bb9528b8186600b915515348bed27⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨667,94409,0xc791ec539103412000000000000000000000000000000000000c50e0dc036efe8b000000000000000000000000000000000000bd70560c83b5a5c00cf9ae8d96e23fc300cb3f6aed034aa6100cf0f9697c2436bf00c9964e17ed01c3500cd36a4c261264c700c79ba57c0d442d700cb2458fda66d46d00c5340337c1f5ab900c764372c61fdabc00bf852bb76bf5f2500bd9eb3f436d52b300b3f213d56e54886000000000000000000000000000000000000c79d449dbd2e927000000000000000000000000000000000000c51815e5e0ea683000000000000000000000000000000000000bd99c2053fb7e8a00cf94bb1e43e47ba00cb46e755a1bb87a00cf0d39e6b1fc8dc00c9a063e40005c7e00cd354a06efe511400c7a71cb8433298100cb254c1edd9a0be00c53e74e779aa0fd00c769f2159807fb100bf9acc7d5314d6700bda6d9cb8ee3c3700b50d57b8ab6bbed⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨887,95439,0xcf92455a6001f0a00c77a2e838dfbcd600cf06c97ff8a66f500c5dc3ba8beac8ab00cd27a839a27962f00c3db1986254f39100cb0df80ccc8bb8100c151133e013047900c72ff983d3821c100bb4a65b18c4baa900bd4f632e16aba5e00afcff0b2fa93171⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1270,96453,0xbfd02125350fe6b00bfe0f0fe40bb87a00bfebfba3283957700bd03f0648a204d100bd339a82b8ed1f700bd4ec31c66d167f00b500373fde594de00b726896a768f0a000b78cd0472ddb61a00c90ed92f1b2b07500c3a15b8c27578b900c75d4c1487e82aa00c301ffd86ef4d9700c580935e977d9c100bff381693b9755700c35290090929ae000bd5ffefb56ac85d00bf5eab5f6e25e4b00b7cb6868589d8b900b5dc062335386e100ad42667cb644e7e00bfd02125350fe6b00bfe0f0fe40bb87a00bfebfba3283957700bd03f0648a204d100bd339a82b8ed1f700bd4ec31c66d167f00b500373fde594de00b726896a768f0a000b78cd0472ddb61a00c90ed92f1b2b07500c3a15b8c27578b900c75d4c1487e82aa00c301ffd86ef4d9700c580935e977d9c100bff381693b9755700c35290090929ae000bd5ffefb56ac85d00bf5eab5f6e25e4b00b7cb6868589d8b900b5dc062335386e100ad42667cb644e7e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨536,97281,0xbbf26713d3db6f300bd01c64ade00c990000000000000000000b92522a3e133bd100b959c54403910390000000000000000000b157cbdaed006aa00b36e371399a5aa700c521b4456fbe7eb00bfbcc3fe86793ea00c372cd2828e23ec00bf110ab3bd8022500c1970acffa58fbf00bd07c19a3e9d07100bf6d233e08688c600b97ceaf85bddafa00bba3fb66382df4600b50c913745a19b900b3071cb2670362f00a965b3ad7515f5e0000000000000000000bbf26713d3db6f300bd01c64ade00c990000000000000000000b92522a3e133bd100b959c54403910390000000000000000000b157cbdaed006aa00b36e371399a5aa700c521b4456fbe7eb00bfbcc3fe86793ea00c372cd2828e23ec00bf110ab3bd8022500c1970acffa58fbf00bd07c19a3e9d07100bf6d233e08688c600b97ceaf85bddafa00bba3fb66382df4600b50c913745a19b900b3071cb2670362f00a965b3ad7515f5e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨575,97278,0xb9147f8f8dabc2f000000000000000000000000000000000000b565d3577c45259000000000000000000000000000000000000af053116edd0ef500c133d8af837bcb800bbd89ec055dbea700bf8ac27bea59ef200bb23201ed6a81e200bdb452e60ad9d0300b91bd4809a8be5500bb8d654a9fc00a700b59a871895f61ae00b7d68859a32f50e00b1006b7231dcf7900af1fe0eac034fca00a55c0e14a5ff024000000000000000000000000000000000000b9147f8f8dabc2f000000000000000000000000000000000000b565d3577c45259000000000000000000000000000000000000af053116edd0ef500c133d8af837bcb800bbd89ec055dbea700bf8ac27bea59ef200bb23201ed6a81e200bdb452e60ad9d0300b91bd4809a8be5500bb8d654a9fc00a700b59a871895f61ae00b7d68859a32f50e00b1006b7231dcf7900af1fe0eac034fca00a55c0e14a5ff024⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨755,97113,0xbd4906c64f291ed00b7f980159adad3a00bba66aba69d662500b737a3708df948800b9d2230ce4eeded00b52e22abdafcd2800b7a24da17fc3f5300b19e910c21ea40a00b3d32fd3cca204400ab8a5d79fe6f4b400ab09c70f6f1448200a11008629219bfc⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨401,119027,0xb3212435c7c2a3a00b32d0f65a6f508b00b334e3545572d3000adfb6af24e1ea9e00af2fbbbf2abc2b300af4c3c962ff75d73ea53b242b3785e5b00a7b4090e503221700a929c2588c12c2b00bd622f4fff6a9c300b79b8a75982f80c00bb71e7ddfbee9b200b59a4e0d0a9ad4000b94602c0b9a5dc700b33a389859a180f00b5c9c1a8a8ffb7700af5e52e64e4783900b174a2802a23b1b00a95a8fc5b93a9aa00a74d2787073d825009d5134e24f4b737⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨300,116217,0xaf1f0af978fac3b00af2a46ae1821c700000000000000000000ab0d780ba535a7900ab432dd29ef5a930000000000000000000a1c511bf8049b6700a5099484f23796c00b945cab83d9e1d900b37af0df1d6239d00b75c58af30d0e4a00b18336ece99e18100b53c23b6b51a2e600af3220fa73e7f9600b1d1eff4d8564b800ab67184523778bc00adaece772b6878f00a58ca61d978e22e00a37ce8424b62e600099815fb6673e86c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨323,114588,0xab2cb228c4f9128000000000000000000000000000000000000a73beb25f57b46c0000000000000000000000000000000000009f596894a9b110800b53bb2beb2a6e8600af6ed4d47c806a300b356e65afe8a96000ad7da0bdbf83c4e00b13e3d29edca6e200ab35ae3a940807900ade33c32947685e00a7703039ffcb20f00a9d48a95f8a264d00a16de83c377988d009fa1ac22fa80ad00095656b03c0afc1f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨351,113761,0xb13e6e5dd5b541e00ab705268685912b00af5c3eed77f4adf00a981e43dce6d6ad00ad44f80f9d66bb600a739f28f6f5b44100a9e9776a47d4ac000a3630b9a6c7265d00a5c2fab2ed53410009d02fd9c70de372009b8795fc69b06610091062b743958ac6⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨310,114327,0xa31e279d4f4ee8200a329439c9e58d1400a3308f77c67f555009f00b29207a0ad5009f32e7353d47dc9009f4f82772a52a3a3e953c6ecacf959ec0097b83993ddba99d00992c48ec08a481b00ad471beec9300a200a7766d633548db600ab62bf2e2b9d9d000a583e16697825ef00a94502c1ff9e06500a335880694fe15100a5d64c79aa0301f009f61a98ac7f3d6a00a182c2b014948a500995d59dcc282c340097560dce5303be7008d5a82e7874f6e3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,115058,0x9f23f86cb5bffa2009f2ed3688f385bf00000000000000000009b131dc79b34411009b492fd2cee4772000000000000000000091d3c5c1573706900950e92e38d6242c00a94b6b2833084e000a3778875b7c330e00a765b45c9643b5800a183a70966db72b00a548304ed19f44c009f36685747afb8800a1e6a7de33bf740009b6d5684dd12f46009dc17cab3160774009592860a9105aec009396f510dcde80d008991a4bd5afc792⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨283,115034,0x9b36695b8e7210d0000000000000000000000000000000000009744f6ed7e38c800000000000000000000000000000000000008f67b57564083cc00a551931fbb37b7f009f7c304fa30d42e00a36d2fbc7d6f1c2009d8a1fd7f38e0e200a151ea2278ae69b009b3f52e10a84d44009dfe90dfd6b74b5009779c7cc418feeb0099ec1acdb5542f90091773cb4a15c5b5008fc1d94bf040c2d008577d53b3b712fc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114955,0xa15d70d4a17dd31009b8703b2f50ba50009f7a396c8a2df8a00999599989700e72009d5da946889310e0097475baed9f9066009b04e21effb285500936fb0731a55f6a0095dd7a54ae6fb9a008d0ece75603724a008b983d1c8259d0100810cc363f8b413b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115572,0x9330db852ecafdb00933bf28e9507aad009343592ff5692a5008f16f339e6bffb9008f49193da12306a008f6572d5ee889f700857863871cd05c10087f43ffe8cc72420089484c31f87f86c009d689dcb67d6f930097929f312d3baf9009b82ffc9d1c197800959cdd597894b4f00995fd7d222f95560093483fdef4412eb0095fa5a96f776c79008f7743e197f3a690091a3ea01b7766ae008979e0d6fea4313008760bac55a109d0007d7694809c3168b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115891,0x8f32cd15b1c3ff2008f3de9b4e238aff00000000000000000008b2268a3dae723b008b59db044403e61000000000000000000081865ff1e62ba2100851589b826291f90099658f572561e0100938e1bf5a21a29d00977ecfc9dd48200009197c8bf063073c00955d3ca4adabdec008f45913b3fbc2b1009301bb903c58b52008b7e4e5b8c9cafe008ddadd64cbaf97100859daf4a58bb031008303592a3c7216a0073522aa16a36c57⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115595,0x8b3919bb2aa2fe6000000000000000000000000000000000000873fc9305c928040000000000000000000000000000000000007d9401711126d7200955d70e6b4f0cff008f8502cc9cd4ed1009377729b0708e6f008d907684556d5ce00915908efc6f73c1008b421c8879d50ab008f01e418d81a548008776253eae38c970089e25483540d14f008147cd8e437fa5f00791841020d7b0a0006b145a63d87e3af⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115517,0x9156ee3abefcd2a008b7ddc4f91b979f008f701870134a3600089883a75eaad7e3008d4fdca4278544a008736cb402e2363c0089e77e65c61f549008349034ff07fa92008597e3122c526dd0079d6ca13cb79e77006f1af0b4ab180db00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116868,0x81efe8a5216542e00830652f939a1e1d00830e75d671cb749007d58e59c0cdca5b007dc8ff0102af335007f0017a2771033c007122dd0e295bc68007563aeaf6d79fe50075e6eb6fcaf191e008d4af74c044483e00876eb169947d548008b5cfaebc378b5b00856fde8407d2f63008931e85d7f8a6ad008314010f1d7cec200859732a37b2fa12007f118669cfae9690081016ba790d15da00771a40cf72c00720000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119027,0x7db1081a3cafd3c007dc8e2258b00d670000000000000000000791d382e1d0acc000798556d3143102000000000000000000006bb62e7287674d100716ec4bf2db8a7300892f32c7a18f2b500834d439375dc74000873946eeaf5d98a008146bc7fc9ed2a400850b97d0ad905df007dd8adfa14c57e000815e6336daf89ed0079c5752bd3e9fb6007be5c6696adb3160073230cf7272e6830000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120659,0x797daa58e8b7b7700000000000000000000000000000000000075148d8dc35719300000000000000000000000000000000000067c3d6c92232db400850aa8e2b518329007f235adffdb30e600830fb6a6a91314e007d1969be9f70d7d007fc91d474bae51c00798ed809bc3bf40007d291355f6777ce00756f0aa16f0ab410077b5c95113b6c50006db6769f8d549f80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121875,0x7fc82ca5d4a69b00079f03747d69c931007dcb9bf77daeff60077d91f010edc5d1007b7c1d8d271437f0075467f81a5592050077df2375f6049930071085d3cdc5adce00734eb2a1236d09100650e14e267159510000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 21113778143104613874471293800056563289635144368736541127902461

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
