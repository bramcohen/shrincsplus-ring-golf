import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,54,29⟩
def factors := Factors.ofNum 4297 5341 4484

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34f7c238a8bdf9000000000000000000000000000000000000d54f7c238a8bdf9000000000000000000000000000000000000d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨65,65538,0xd57d7fc8a53ebaf00d54f85ae7eed56300d5fd261ed6d7fb800d5bfe598501138d00d753394e35278b200d728e9503ecbcf200d7c23580d0c3a2e00d783ffe99a444d400d92334c7358341000d7cf4937a578f7c00d91f36599ccb91500d1c2dbdb407f721⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨54,65538,0xd77ae408683ff4e00d77d847348fc53a00d77f3e132d2f7c900d73d2455b6a27fb00d74adbbb188182700d752ac79f4d952700d1d484127ff24a900d3f27e04317227000d540f3ee785513500db8022a4cce48aa00d760f44bf6eea9f00dba082254b8995800d77c18d2979875300dbb120bbbed11a600d7806af365ec0f400db9f64e0f11806b00d757a213e90a07300db3c852aef8b3d200d56cd685793e80f00d5d8f623214192200cd59b457234493500d77751d444fe04e00d779f23f25ba63b00d77babdf09ed8c900d739b53244f943b00d7476c97a6d846800d74f3d56833016700d1bf49d0a3b26bc00d3e7e0e3435237b00d53ba55e01451ba00d9148d93936746600d75dda7995b1c0e00d92c489caaf510600d778b201049945900d938c8ff6e8990800d77cd8bf42aa1f400d92cc83b3f8906c00d75432f07760cb300d7ca0ec39c9d40600d56787f5022e89500d343e01ee91d2b100cd46f072b015d44⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨59,69344,0xd5f8e35b280c54300d5fdc52105d4c6e0000000000000000000d53a058b7a3a14100d54b4f2e64279450000000000000000000cfa9aa794e4efdf00d17511f228a158e00db9084f79cc309a00d75e5153a696b9b00db707b27ee61caa00d73d2f9693e9e7000db3a8e0b6bac04b00d7008f1c5adafed00d9da44c4e710ba700d55687e00d8728f00d908df2a2807b1300d1f4f5d3c52785500d1e23b2f52bb55c00c9a942c09d58fb50000000000000000000d5ed1389dcf577a00d5f1eabdb1fd2540000000000000000000d52f84b953c1d3c00d540ab1eaddfa890000000000000000000cf6a8852cb7366500d153de68e9a9e9100d9233b2672ac53c00d757b6c65d5d7fa00d90cc521beec03400d736ceae813c13400d7cc42fe756eeb100d5f53ca1c7820c200d75c7f369034b4c00d54bcd7394ca5e700d58619a9108c5fa00d1d2c23086c81cf00cf5a6a1a0338ec200c92690e9d4cb6d8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨56,77019,0xd3e9bdfee199b11000000000000000000000000000000000000d3073c8fdc35a13000000000000000000000000000000000000cd8db212190ee4900db03f3aa485c57300d5b66ebdda6ca0c00d9acd6e2a7c988f00d561be3a9a6b55000d942222a024ba8200d3eeb06569b681d00d7a31ccc37c2a3e00d3156e17b165daa00d5852b06dd375f200cf354dde15081fd00cf3765408259fb100c5dcd4614051787000000000000000000000000000000000000d3d0fe8fecba608000000000000000000000000000000000000d1e6afcec3d7295000000000000000000000000000000000000cd33c5b8591375c00d77cb232f7d11c400d5a6f3bf190371e00d73b4e5987196ed00d5538668c8943f900d5db4e9f6259f2800d3d5d70b153070e00d536cd98aa3607200d3013863afbf17900d321b647001ebf000cf0471f1df9db9700cbc59e152421d5400c537a2a3dee788c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨189,82763,0xd570a69e5fc1d6f00d3831a4692c385200d51c510a090af5d00d31e419f3a636ca00d38949c0ef05e8b00d16261bdd48989e00d1d01a44fe6ae6300cf4ce695b79b81c00cf7743d433fb6b100c9e9865ab2d260400c7f92c35954943200c12034d48b6df29⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨342,87317,0xcdb86ba54f6109000cdc4f5ee37e912300cdcd325a90f309500cb312fd2b9f9ba800cb6042d385a8dbd00cb7b1552cba85dd6ac356000fda707d500c5bb41f7766d9f400c7296593477269900d5725d68cf50b2500d129153daee2eb000d5098303501751800cf9c11c8e8ff7b300d34dc84da9200e600cdd2cecef37306d00d1586c0da81057f00cb8c1a8e6981da900cdbebc8e1d7b0cb00c757c47376e509300c59ed796eafa50d00bd4512253a0d9ff00cdb97c453171f8100cdc6068e19fa01400cdce42fa7303f8600cb323c855c2708100cb614f8627d629600cb7c22056dd5ab86ac35d3a64f0d5f7d00c5bda18eff6761a00c72a955f0bef4ae00d3e37b377160a3600d129b0de6cf75e000d35c9a6fd0d903300cf9ced77344223100d1b8593fef1088600cdd3df6ed583f5e00cfca91969ae7f0100cb8d27410baf28300cd2f089ac4b290500c758f43f3b61ea600c50b26972c55ef100bd493b49221745b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨423,90554,0xcb15e0ccf686da700cb1d5cc8f3dab440000000000000000000c788c58b4a6f31100c7c0a4038d4f5690000000000000000000c117d40e365a4b500c324b65b90b921100d1fa4cb22ff84b500cd9039d961eaa5600d15e0024f6e762700cd0b48b0eefea5b00cfa7e4fba2b92de00cb229103a0b405b00cdac68f5d51369200c7e5d1801f5584900cb239aeaf441e1e00c3a3fa8280afc7c00c1fae6d47c45fb500b98976a1cd604870000000000000000000cb171f3fec32e1100cb1e9e62e0d6f990000000000000000000c78abdd5291888700c7c2b1d814432890000000000000000000c117e9d561efc8f00c32631fe0680f5000d14b50ea693bebb00cd91e67925d5c8200cfccc6ee0b498f200cd0c6986b66a16500cf183169caf0d4500cb23d4c355843aa00cd1d3963058a4c700c7e7ed000daac9400c98880eff783eda00c3a5af69a35f9af00c155fa8bcea7ec400b972e5d312425f7⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨464,92122,0xc75e1d30c84a0b7000000000000000000000000000000000000c50597773f0b560000000000000000000000000000000000000bdd3c11beee51ed00cf43ad8ea593b4e00c9fc25609c247f200cdb85d3836d873f00c94dfff4e603f0800cd06b6032b21bf800c765770da66596f00cb069de2bb1960900c523a353fa8a19300c760da4583db78600bfb0a69db992dce00bf2947a5691e1ba00b5a04e7f49e33ef000000000000000000000000000000000000c760365323c27b4000000000000000000000000000000000000c5070d5bbf54740000000000000000000000000000000000000bdd0f47579df68b00cda8233ba67116d00c9ff45b720f0dfc00cd223357eed9cbb00c950072f865fe4e00cb5b92c0b4b2e0c00c7679674f3b8d0500c95dba72970926200c5252dc7eaf1e1d00c5da5a234d1340300bfb0e264075f64900bd92aba37aceb9900b57bb694ce9b899⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨553,93056,0xcdcdb617cf9436b00c74094d3f55c60500cd3692fab2608f800c5a0222cee627b500cb6c5dbadd70d2e00c3b3bd02fffdac700c960f4201b1312400c14e32d183919a800c5b70365058636100bb82aaf470cde8700bd67dc40e92089a00b16fae62830921c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨769,94306,0xbfced05266c145800bfde3b9a06e1bc500bfe85c0fe7c16aa00bd1a91ff66360c800bd49d3fb0c29b2800bd64c13f0eb6db600b55fea5091026a100b77275ad71c022f00b7ea27ca530b40d00c7ed5406f1f5e6700c37f89c37fe200600c746693a5a57a0300c1e8323a51f463400c574daca4a3ecfa00bfef4249bfa158a00c359d1cad5fc9bb00bd75d7772cc9e0c00bf8a67bafc4bb4d00b919b4825ab43d400b76441c516a25ba00af222279b76700000bfced05266c145800bfde3b9a06e1bc500bfe85c0fe7c16aa00bd1a91ff66360c800bd49d3fb0c29b2800bd64c13f0eb6db600b55fea5091026a100b77275ad71c022f00b7ea27ca530b40d00c7ed5406f1f5e6700c37f89c37fe200600c746693a5a57a0300c1e8323a51f463400c574daca4a3ecfa00bfef4249bfa158a00c359d1cad5fc9bb00bd75d7772cc9e0c00bf8a67bafc4bb4d00b919b4825ab43d400b76441c516a25ba00af222279b767000⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,95214,0xbd0bd374a5062a700bd141e4d2f1f31d0000000000000000000b959fba280d615900b990294544dfcc80000000000000000000b3036dcdabba4bc00b3f069e128cea3900c51d184e4e1869100bfb97f1a377db7000c376078928e3e5800bf16be3ec1ad40900c1a9799d0726db700bd19e5a2abb1f9200bf91639535a89d500b9b445d1699350500bbf8732ff26653c00b55ea634d60b0b800b3bf896cd383e7200ab50cb1cc9b96050000000000000000000bd0bd374a5062a700bd141e4d2f1f31d0000000000000000000b959fba280d615900b990294544dfcc80000000000000000000b3036dcdabba4bc00b3f069e128cea3900c51d184e4e1869100bfb97f1a377db7000c376078928e3e5800bf16be3ec1ad40900c1a9799d0726db700bd19e5a2abb1f9200bf91639535a89d500b9b445d1699350500bbf8732ff26653c00b55ea634d60b0b800b3bf896cd383e7200ab50cb1cc9b9605⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨476,95230,0xb93fcddacc6f06c000000000000000000000000000000000000b5c423602d53ea0000000000000000000000000000000000000afa444bd1f8001b00c146e74007fbb1d00bbfa32c06dddbed00bfad9fd5e84dfcf00bb40a2ee60311f100bdec05457babcb000b94751596493d4500bbd6fc026f6967700b5fca2fde4aa0be00b92f00ae7e8a6f300b170475af5d6f1700affe15c993796d800a7632b7d48eb31b000000000000000000000000000000000000b93fcddacc6f06c000000000000000000000000000000000000b5c423602d53ea0000000000000000000000000000000000000afa444bd1f8001b00c146e74007fbb1d00bbfa32c06dddbed00bfad9fd5e84dfcf00bb40a2ee60311f100bdec05457babcb000b94751596493d4500bbd6fc026f6967700b5fca2fde4aa0be00b92f00ae7e8a6f300b170475af5d6f1700affe15c993796d800a7632b7d48eb31b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨586,95055,0xbd792660f94168f00b9243a1e317316a00bbf0596af75df8d00b7729dbf1c621ce00bb1be7f9edb8d9d00b578b0e9dd3f70500b90c5368bab9b4800b3188d7856e6e3100b54858fa0e5bced00ad4d1bb38001e3c00ad0cde876726eff00a3414d98f0f6d81⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨338,101208,0xb1cc6a5394138c500b1dbce1f3f8ec3e00b1e5e9aac82532400af08335fa9634e300af33dc96a78805500af4cbd3687a82826aa72168bcddfd9ae00a944e02c2ec5a6c00a9b10d43b8fe8d000bb4496343e0a96000b5b8594d5378f6700b990067f50b4f0e00b504ea896e716cf00b7a95c3477c5bfa00b1eccc8b52b9ccb00b5702a9628eced100af5c8683857569300b18cfd246c2619a00a9f341aad3dbd9d00a94a43ee457e1b8009fbe55eae22da36⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨300,102263,0xaf0cedec1e6036c00af15303dc79b06d0000000000000000000ab46ed26035d00c00ab793b8d14a931d0000000000000000000a3cf7197248dfb500a5b47faa009bf4500b77c0a72ed6fc5c00b1fd31f9ab0841700b5d06be24b193d500b12b8d86f239c0200b3ecc33af73510100af1af1b40ad3a6000b1b2c659ff3325200ab9ac15a46cdb5900af00bdbbeed53cf00a735e58a30af57b00a5ae4053082ec6b009d16bf730569726⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨352,102430,0xab45158dc609562000000000000000000000000000000000000a7ae70056ce6f3d000000000000000000000000000000000000a17a1b08e21b62900b3bdae8e5de7cb100af2838eaaf414d700b3106936a490edc00ad5d3bb83a86cc900b122a14d908dd4600ab4c9a1c7d80d3a00af038c7152040a400a7e32fcc54ce1ca00ab3807758ea4ed500a3466a849b8b3ae00a1fde972867e7bb00992e5177ef17c04⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,102597,0xb1094bd343195cb00ab5d749819aeb2700af439b4b258420400a99af954bcd75d200ad5799a59a9573f00a7844530e75e2b600ab2daf2187c8af200a50d4d32fe2f93200a757a615e61e653009f2e6bddabb57fd009f0f7a16d00ce6800951b99657f89ab5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨310,103652,0xa39cb9a733dc9bc00a3aa76ed8a5064500a3b37cf92d6e8f7009fd26540c664f5c00a10f47572bc7b1400a124fa0655ea0446a9902debc9e0ef1e009b1d6f4cf3557b9009b7b0d2b1598efa00ad3e043da237bfb00a79cb41e6d261e600ab7ee3e9fec6e5a00a5dde8efe56245500a98e1bdd889ac4700a3b9a2cab693ab200a7519ae0645d8c900a132bed403ccbbf00a3670e73913d2f0009bb4587a9254df9009b3174967c9d6a6009190106881d7043⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨273,104489,0x9fe59d61ca5786b009ff46682227475900000000000000000009d23b1befad8a1f009d4fcaf03ad1312000000000000000000095a3ba3dab1a8d60097847ee36a35c1800a9745fe16f022ca00a3de0be0ba4047b00a7bd97a719350cc00a31377c7a776a2800a5cf7d2266d9b53009ffeb431d48b36c00a391c7bdc4e3143009d6d2bee7d02f65009fd4beedf3a2c25009911f6ce71fd880009791bd58f0c19ca008df8b3c0fe72b48⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨321,104494,0x9d2802d09f125d30000000000000000000000000000000000009983b9196bd7305000000000000000000000000000000000000935955f81cfe7b200a5b650207ca454e00a1177f34e30440100a506c26b295b013009f434eeb9dc55b200a3134ff805c254f009d2ec5ecc95c132009fe3f7d31213b7b0099b2390ef1236e3009d1fbf5d604339700952538bba5a154c0093e1f74c7752891008b15dbabbf6e220⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104539,0xa3065b2515e0acf009d4bf4b850db29300a13a3f4e598e9d9009b7f84b53d12529009f48205df80d2ce009964d24881194e6009d1c00dae85d8a80095e9f1ddbcae4a0009940dc9ca052c7e009115c2ab7e338ba0091037d34e88c9a70085e9fa1cbdf8e78⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105180,0x958318991f2d46d00958f2f2841f9a64009597404f7932a640091bc2ab276981df0091fefd4fc31b24a00931262046197da30089ea36b9ad3e521008d1a967b928d76c008d6ac4914189049009f37dc17cbe89580099899d7e5e95c19009d7244018b5027d0097c1aa455d515dd009b7cc5ded6219a400959c97eb68939d50099407817aadba7d00931e40ce7e6e104009556bfbec568b98008d9d9f246d26d04008d0c6be45911445008364648a08b90eb⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105433,0x91bb9533873f8ca0091c8eb8ffa2bc3300000000000000000008f09292660dc2a3008f30dd898c4295e000000000000000000087221648f22f2760089510b28d784bee009b604c22b84ed310095bb7f67dc2d3d90099a15013c69bd170093fa1dcc12c44510097ae772bab02a100091d21333c1824890095724d6f7f7f21a008f4ae31957e96ed0091abe33ff184b6e0089e166eea68ab510087cbbc63a181a81007b1fd54c21048aa⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105205,0x8df79e21ccf03410000000000000000000000000000000000008b3c7fd75ef4c47000000000000000000000000000000000000833a1db6e9de8060097836c4ca06f7dc0091e79674ea447d00095cc283791739070091173b82ac323f10093dca15c8d75d06008f01c64643f0f8500919b5c695825e03008b662aca91e2fab008dd17af07c6190800859676a48a781c4007f9dc50099c653100735cc08d1ac0d16⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105446,0x93a94f66268f0b6008f0b5c683d2aa160091f676f4c30866f008d2fe7e80698f410091005255f301f57008b1195787879c9b008da7dc18eea54500087579b26c978e600089a2328679231f4007f7014ad99d62440077417febd09e66600000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107229,0x85dc8546af62ac30085f5d1b7fc3b1b00087021259ca6c0710081867f6ba6785d60081fb91aa91909b200831a9a4a441e8f20075c6d0e389c22c2007b1615f76321c19007b7cb12a844be7f008fc4b78708e0e44008b1a94b2baa60f4008f0524066a9649e008937acace1e8a70008bfc0650bc104ec008706f3a79324e7500897e1c5fe03550f00832ccf03125d5df0085225c1db56a5ed007bb95a2a86965ae0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109789,0x81bbfb9a178ffa70081d205c328e414a00000000000000000007d5fe9b7f4d997a007dcf2f4b2de7d9700000000000000000007156963027ae1b800771ec0de872fe2f008bc1d3bb7afc4e1008715f5b54d503f10089f99046c5553ce008529b51dc43ada90087dbc8527f1bd530081e0a37bf03900b00855d8509fe2b540007f09dfbf2f8c039008121c33ee2c9d2a0077c71bcdff967b60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111633,0x7d9fd082edc6fca000000000000000000000000000000000000796a77a629ec35c0000000000000000000000000000000000006d6143c1a72d1880087a819cd2032b670083042e705c054440085d4b5a46fabb39008111c3d45aef4430083b153f64e070cc007db077bd5317bb700813b802794dbda80079cda8efadddb93007d11209a79223f0007356ce9e2f322c10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112884,0x8382fedd9b49529007dd888f6e2f0fda0081a673b4fb67d0b007bea4fcbf1f986b007f7f85e8bf4aa7f007978e884910f963007d0df371fc03bed007565939d1f5169d0077ae01a9f8bb3420069a651dee430a8b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 330282432809717967782738525485798228746742515576366690985712622

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
