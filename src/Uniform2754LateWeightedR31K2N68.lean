import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,68,31⟩
def factors := Factors.ofNum 4261 5115 4417

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3414a05c20924700d3414a05c20924700d3414a05c20924700d5414a05c20924700d5414a05c20924700d5414a05c20924700d7414a05c20924700d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨45,65538,0xd5d4b54e592640800d5d573b1cd925a10000000000000000000d72f6e991573b5f00d73202a51a6a6f10000000000000000000d75229830e0ba9c00d765f9588ad1ece00d910f6c8317763100d509414172ae39900d96c5a36004f20c00d562350b93fbd2d00d9e5dd711dff34f00d5d5f567aac87d300db432cd30e592bb00d733a57cb00843200dba654c38b46f8100d7721959b6eb7d000dbc58fc0c05a9bf00d310b080e28c7f80000000000000000000d71fcd8436311c300d72044649f6a7b50000000000000000000d774592f2b34d2100d777916feda7ac60000000000000000000d79d653df0d535300d7b622d7da160b000d573e4afc0f779800d545f3cdf7aca4a00d5f05c06430db5200d5b32871f13faed00d74aceb16d7099b00d72095620541c0d00d7b77d9748b3f2400d7799c7a854e34400d91d48e6592aabb00d7c5470f50d837300d91f09c7ce32eb200d324624f6582b66⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨58,65538,0xd739124ac8ac046000000000000000000000000000000000000d71a0c644c945ca000000000000000000000000000000000000d51de3efa1c2ea800db35a478e34240800d71cb11c6f8d3f500db50f5e51ff845700d733dbec64e101b00db60e0884af982100d73a080c3966dc600db57a7589035c7200d71e5ecdb85c06300db11fcfda1add4900d548f0b76fe527000d74bf2690d077a900cf97b356ed9158f000000000000000000000000000000000000d7806d5d1ec4f0b000000000000000000000000000000000000d759e1c7496c96b000000000000000000000000000000000000d55ae9c0f1aa60100d7aaeb8a78e3e6700d75dda8626e138b00d7d132458ed861a00d77a3d91b899fad00d7e7e6b0d99974800d781a0421f3b44400d7dc3b3e95e122e00d75f47714f347c400d77af1f6d9cfdf100d590ac46b4e4c0f00d3b541de7441edd00cfe39d2edeab02e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨164,68778,0xd7c8deb40d31c8000d7642cd555f5fd900d7aa36ee9c3366100d7469483d0f858700d773946a14e453400d70e27601d6810400d72303c0ec4275800d57a21f21065eb300d5618da9821d7b800d33f7613ced208400d1285965a909e4a00cbb3608f3a55d2a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨348,75666,0xd50a9de45a29ef700d50f6587e4a69ae00d512892e8ba7fef00d3162094b318dcf00d330dcc7795544600d3401882919555c00cd0d91f813b644900cf3cfd3ce326efa00cf9fe175812d74b00db131730a549acf00d5d2125ffa2fe9100d9cd9f93dd13a5800d57f636ff39814500d9636b22b91c59000d514acb42fb0a1100d7e0537c4d69dff00d349c323aecf3d200d5e1eec8a142f9f00cfdc673271db6fa00cfd81f32dfc2cc700c73bc0e7ab3e66700d508b67383422b700d50d7e170dbed6f00d510a1bdb4c03b000d31396fbd2c1b5200d32e532e98fe1c800d33d8ee9b13e2dd00cd03866e9ce02b100cf37f77827bbe2f00cf9adbb0c5c267f00d7816b33c8d923500d5cf18dd857990300d74493d7efc846c00d57ce86b3c16ab800d5f53b2e16b7b6a00d512c54358c8dd200d5542a079ac9c8d00d347398ace7815400d356556e858786200cfd7616db67062e00cd392c2e134918100c729c75abc541a9⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨511,80579,0xd1d2fa22ddc379900d1daf74e91d62d20000000000000000000cfc30095117e10300cfeb225c94fd5440000000000000000000c9b742e977d2d0d00cbb060571b2f9e200d91d0f5572c0cbf00d3d7dab567bf22a00d7c030a2bb569da00d36a8a65f724d2600d74037846c3084a00d1e07d2926ef27b00d58e32799e5acde00d102ca4829b2cdb00d3666c24eecd5c300cd2ddab3488a15e00cbbc8ad6964bf8400c38cf0712a810db0000000000000000000d1cb5cac929289200d1d34e92a2c1e660000000000000000000cfb8fc3ca9e374900cfe0e9f013b53f00000000000000000000c991311b2f2f18c00cb9bcb6618aff7200d5911ef4cd825b300d3d177924d7478700d53ca5759b66dc900d365611e84945c400d3c5c3b938770b100d1d8ccbf4037b7f00d31b6b72e3529cc00cffb3b17bf7b80700d100155b5201cf900cd23170a47f00d800c93313a6243268e00c3447d1c7c8d094⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨485,84116,0xcf6f64cca122bcd000000000000000000000000000000000000cd51d34bab8f4af000000000000000000000000000000000000c78033151b299b200d5f82949332a0af00d19a96138ed04d400d57ad681750e70900d12c9263af1bdde00d3ffb42826ef2bc00cf74a8bb253df7000d327e63b2f3b1c200cd6bb4259ff955b00cfdb70cae011e4d00c94cd1a4a5f92db00c917790470936c900bfa4f1c00e14392000000000000000000000000000000000000cf6478087c26262000000000000000000000000000000000000cd43e2af15cfdbc000000000000000000000000000000000000c750b3a99a3472b00d363c1b556d535700d1911e7e4ac224400d30c90bd6b5036400d12506218c9a74500d16bf083d1d1fe800cf69aa5e85b34ec00cfa7335ad48422d00cd5d6f9cb269bcf00cd55eb998068a1700c93267383fc674100c584ab98c0dd9c600bf4c7a457cd7354⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨417,87200,0xd118d9c6274fa7400cf33578ad95449600cf984332d096ec600cdad6fda28209d400cf06d047ebb0a5f00cbef1a1f464fc4d00cd1c648d9893dd800c9aa598764495e600c996d225d7fe41f00c511c9b1b744c1500c1cbcbf996410a000bb230f68988e003⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨283,90266,0xc922917ae91b02a00c92b5400bfe47de00c93114d3e88e34f00c57c483cef41c8f00c5b89218163e5f700c5daec183f2b77386bdd2eab6c9691fa00c108521e3630c1d00c15d12e1113fd6c00d10e410f714cc7c00cbabd7593f9a2bd00cf7654d2d271ae000cb1df53d54a3e6800cdc391b5ebacdcc00c9350040e3267d100cbbc2346830169100c5f0b873c1822f300c90deb58ac143b600c190f17a420407100c1020145339e99c00b7b9f3f5351b20200c92349f1e14653300c92c0c77b80fce800c931cd4ae0b985900c57d9e5b622a0a100c5b9e8368926a0a00c5dc4236b213b8686bddb14d2182d20200c109ad92e1ff88100c15e6e55bd0e9d000cf5925b6e20ee8a00cbacbdf3cfaba7300cde0f983e17561a00cb1e914c24622d800cd2392983ca94ab00c935b8b7db51cda00cb21a152afa645100c5f20e92346a70600c767c9396fa729800c1924ceeedd2cd600bf54ad4accf802300b7be32b82bc6442⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨380,92555,0xc565c5041b2d9e600c56fd4ac0f00c7e0000000000000000000c1e9b99366a253c00c31836f2566e3730000000000000000000bb9ac6558a415b900bd76faa6d8bd75900cd5bd55bb2774ec00c9108977a9f297100cbd63609c1ffe6200c7635789c9c387400cb154546712ac0300c576d50174170ae00c9102521ae1771e00c32fc0aad3f217500c5677313044e45300bf043722ad4139000bd7817dbaed8c0e00b535af7513dba1b0000000000000000000c56f2bfb053d57700c5793fe700264f60000000000000000000c1fa7f44a8e877700c320a781bb0338e0000000000000000000bbb54e08392bc2f00bd894b774cbfd2600cf8719add27255d00c916dc3c682cedd00cf0859a9445cc9500c76ba4647dbde8300cd37c29c6c4e69600c580432462f810d00cb31ff4016972c900c33839ee068157200c794294b69df61a00bf0d804ab6de4ba00bfa6e0136a6087100b52f65d803fde9e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨800,93389,0xc1c1a90a43617d1000000000000000000000000000000000000bf4e73d151a9e31000000000000000000000000000000000000b9644e97e18b80700c9ae72b5462749d00c55003d17b0dd5200c920e7a62377dd100c3b38b1b22dd62f00c753d68a87a64f000c1cb4b2cccc79d700c54fe49e6f1ec7c00bf744a59136c2ef00c1c5067855579ff00bb252f753a9cd5400b9dd17a29fc5d6700b1494a4dbb074bc000000000000000000000000000000000000c1da566a685c8ca000000000000000000000000000000000000bf66ca4de69d416000000000000000000000000000000000000b99d5e4c4ccc92600cbe3fdca02993cf00c55f8b12ad8a74700cb44d776b5f14e000c3c88c7e40adf4700c97e1c4252f5e7000c1e4202a9e8a97300c779acb6844143f00bf8d17e5cd4cce300c3fd607e5d353e600bb45d0cbaa959d700bd0c3805a12acd300b1ae2ff14947f67⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨885,93605,0xc928ae0669b37f500c1ba49c2796990f00c78d4640716c46e00c11f56e44f78ee000c5d15298723dee100bf307454a72f7dd00c3c614d08a0df3800bbe8d7a840c3bf400c1259e09a9ec4c200b76aab7b706c9a100b925e7a29a571db00addef1f0686b8e1⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨535,98691,0xbb909f75e5d42cd00bb9cc05f2b6dad100bba4b796b0e521200b9024f8514a246700b927b6c74dc7e6800b93d06a15b1339e00b182aded2217e2600b38059bea48d04300b3f523db0f1147900c3faa50d078c54300bf5be8f7788d05900c341b0c44ab46eb00bdaa8f0048de77700c1657193dd671b000bbaa24e4b8765d500bf4adebb0584ce500b94a8cb7db2de0e00bb97b32801b518700b51e4edfcd90d3000b3caf1e92e49bf800ab66e2af70c3715⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨327,99613,0xb9028f798950d2e00b909818f247efd60000000000000000000b5613b64974e7b600b58ee448f8d7fd40000000000000000000af34fa69865226300b112049946a2a7300c147c762e03ed2a00bbbaab4430a0f5b00bf9d2bdd2b00f1f00bb0dd4649908e0000bdcae58aa4e5cdf00b90e56f4a7ac83c00bbb09d0a7dbb92000b5ad3c8e74d6feb00b91d988238b6b5200b178215218d788d00b136af0c4eafb0800a7c148565a54db7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨382,99738,0xb556ca1f87bf11f000000000000000000000000000000000000b1f4c49353ac515000000000000000000000000000000000000ad09e603d7b8da900bda87a2c59dbb1c00b91c3999958fbd900bd0b9bc36f3f0c800b75b0f7ab74dd6b00bb2a610c7c4961400b55d9f4b0bf4cb500b91af57edb190be00b313c278229040d00b5750afd3d52bd900adade1f9bd8fc6e00ad89522bd20bc5e00a5019c2c23533c9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨459,100073,0xbb1685ae5004c0500b5710f1726ce10300b95d9b5427461df00b3c04466229116e00b78276410d7c53900b1bde04d84410dd00b5667feb4ba380b00af4f71a24c7905500b1bdbc5b52be19900a9bbd5d6712d96500a9ca33346ec117d00a10aae63db775a5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,101319,0xaf03295db578b4300af0b0cecac4c2be00af103b500f395a200ab3f4e42520225f00ab6ebd5316d3a3a00ab89c447127a8fd86a3b0d7d4e83f3cf00a5bcf105ee90d5900a7232abbda0f31a00b76d81dc22131cf00b1dc9279897206f00b5c3d922076689000b11c58ad42440fd00b3e803095d7c5d200af13c2f8debdf8d00b1b4b40440ab5fc00ab9aeacc10fc8e000adfebb462b379c600a74d35a5ed4831900a70fd15d89e2cba009d8c35eac5fa91c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,102330,0xab4999bcab4772700ab529a6858ce03e0000000000000000000a7aedbca84ebfd900a7e81971c7f82680000000000000000000a16bccc23e787e300a340aab40a3fade00b3d2258ca42125c00af2c44c520db2b800b31dc2c2b0e586a00ad63c02bd846f9000b133d64affa0b8d00ab58de62f477e9a00af182441e03507b00a9071493a7018a400ab61eb8e1c4496b00a3b81ce2ec92bce00a37982cc1d38b17009b04d1759561e85⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨359,102512,0xa7afcc884cd5f2b000000000000000000000000000000000000a530261e25c291b0000000000000000000000000000000000009f3ceab91eb0f3f00b129c4bf8bc30da00ab7c928bce9558400af6d0fa334e11b900a9c384f517e847900ad8af1b3123c25b00a7b891684bf56af00ab6a9b99f2c89bf00a54fa80f3dd4fd700a7cdf6fbb8b48c8009ffbc62b337f60d009fe30f6a6bbda2c009730ccd142a0831⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨431,102758,0xad81c87ef1c46c800a7e855107714e2d00abd77dceffd2fad00a720a5e889c5d5500a9fb002b072dc1300a5170fc70a5bef000a7c96db54da5a8f00a1983570ca9f1fd00a515400cd692807009d0a9a52f725bde009d1d61f577335f50093427f097cdd89c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,103835,0xa144597b37b675b00a14e3974137243100a154b5c0d13f5e9009d883909382f03d009dc1f2306b0e964009de2d60266ba88b86970b896579dbe3000990e9a4990722ba00996121a8918112700a9f5e8ac9fdb45200a5390c12eabe08d00a92ec4787fc1f2400a36c8aa018475d200a73f2b0c870d43b00a15920e780ac5d400a5172ebddfb922b009df7b4ece62cb6900a14103abc3d8696009993a3c9118e46900995a432015869aa008fe6776e93270fb⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨278,104641,0x9d9e718929a2882009da9b6126b8216800000000000000000009b0ad95071ee385009b2dd2f868d245b000000000000000000093c67f85d01ffb100958a5c2d8757b6000a73efa1a87584b900a189c01e3566c7c00a57e9893cd2941b009fc876c3c1985f100a393875113c7683009db18d9fbdea03b00a168323f283e1fa009b45136b9846095009dc0493a814ee5a00970d3e42cc12b7d0095e4e5aa5122764008d43b40de927ec1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨337,104644,0x9b11449f03da1f8000000000000000000000000000000000000977bbc7dfc8ed53000000000000000000000000000000000000918e42571d035b700a398086c6e36a9e009df44c6f805627200a1ea4645476ffeb009d22f3257e965f500a1042eccc658492009b16c55429fc139009dd589d5e71bc5d0097a26c148e42293009b272161f9893e300933ad291b869562009338f1b770585a700897ee2a23162355⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104766,0xa10960d22aa24d0009b4298586262413009f3e4497c4c9c6f0099765aac84d66ea009d5039984ed3ac3009763f12654cc428009b2a9b01e8121aa00950108f424adce400976615fa37c51f5008f50b9e4f814740008f7575feb9ab2d600857be80aceebd83⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105437,0x93a56584078c9d30093b17472ade25090093b98082e7611a50091018748ac8e53000912495c2c6155740091386737d656b94008959885e5dfeb9c008b6ec63f1c23931008bcff9cf8c34c90009d561b047f5d7ed00979ece35c41ce2d009b96b38d79320450095dc1fccfd9d46e0099a78abe08bd5ab0093bed4bff51604000976f07b3cc4e493009144dba3ac27eb40093a686766afaca8008d06d00c697a5d4008bab2105d7dd39000831f92194ebd627⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105670,0x91102bfee51388200911737e0fba8c4400000000000000000008d638951dd95c4b008d8f10b90905e320000000000000000000872d8b50d5685aa00890e9b33d7c006e0099ae32bc62f088b009504914c9ab15e20097ff6984f024c2200932b8f89a0a6f0500970c2ba2fbe207800911c0ba2f0db64f0093dd7bda70b7efb008dab8b06fa064c100912ad5e5838c3bb0089684c9e7eb517f00892fe6a2453b1a2007f87d3cc5cf1101⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105092,0x8d5b8050e2b574600000000000000000000000000000000000089e0a53d4cb156300000000000000000000000000000000000083b1bf5898bff8d0097087bc83c1526a00914098798a5131e00953c0706099f9b3008f72ef338055ae000934e0a97d6dbf6f008d625d664155ff000912c3156582b6c2008b08b78fefdf512008d7616dd3cd93c400857f72559f7d8e8008510808d39a8fae0077b4d544b407fa1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105030,0x933b7b208b1f0ce008d7e0ef3f11bd760091783f82b7f0024008bb892994920474008f89e9ad4ee3c6100899d51b7515c015008d5787fc3438e0f00871f599efb33314008982c071c1f07ad00811106940a31871007d41afade8d111100713d79e06f42bc0⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106399,0x85964a23c1a15dc0085a9664f817b4d80085b438460ab552700818cffe81f83e480081eee75ac6831c600830f8d47aac4b59007767fac159b59ee007ba2328750dae4c007d1d35163d90e37008f6f91b46af98630089bab77df895958008dadf5e96ff6ca70087f2342dbdad233008bb0f35f4b65b230085bb97ab9363c6f00895e94d101520c100831ec6f00c14ab700854d4c4c992ec58007d4a33cc3fc647c00753471b54e8920b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108455,0x81ac0533fcb625c0081bde0c6d19371d00000000000000000007da5099d487c7d4007f03fd9da2c928f0000000000000000000730f26de5eac7ec0077af3b68f839063008b93c9b68d3bba50085e274bd6239ee10089ce9c9a0bc2d6d0085095389f8cb6a70087c68c2b4eeb2720081c9be27106ffde00856b19b04ce150c007f228523b0b0ae600816ea70cfda385f007954f5781b4ad9f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109809,0x7dc35d8dc1c49cf00000000000000000000000000000000000079dc7d3033789910000000000000000000000000000000000006f179a71a599ba40087a97623a4217010081f9b1326f11b730085e1744cfd16a8e0081128e4dba0cfe90083d2ea386fd7001007dd212b7d4fb62f008171065d31c7131007b1d339952c0f34007d7208f18266b0a007501c396d2989620000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110929,0x83b3f67ba6eaabc007f01f8441f173730081e740da4f7c69e007d1408be75059c2007fce7951098dc680079c5a5a25e6c460007d5ccc8446a70a50075eb9fead9987f700792fe2271e1f48e006b4e4262ef3b3a70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 138211655329187231202394897751013845222985729545904010617535268

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
