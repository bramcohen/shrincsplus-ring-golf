import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,59,29⟩
def factors := Factors.ofNum 4282 5249 4457

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d349b4c39812b0e000000000000000000000000000000000000d549b4c39812b0e000000000000000000000000000000000000d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨57,65538,0xd57952b22d35a4000d54b702fa3c142500d5f795ccba47c8d00d5ba74f891e8d1c00d74f8d60d338b6300d72558672d3890b00d7bd7d5ad79d80000d77f828d4d3e18300d9208002114ddd300d7cac22700c97db00d91e8309f8d59c800d1f11ed340afd41⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨47,65538,0xd77a4c405f4239000d77ce497c65321100d77e98e9ceb77c800d73e3a6ebe4af1300d74bc9326a4f66400d75382ca85f8fcb00d1fd624d4c2d9a000d5022c07c45192c00d5492d8e26f7b3800db7e70e7a1cf1a600d75f7219933f53800db9ef9e62e7f77400d77aca9a3fa871900dbb01f02fad42d400d77fc22ceddb57800db9f96fa7088e5000d75869b3928e68400db3f4a3c0c13c2800d574a25a119e4e200d706c646fff97b100cd903c735b73de500d77648e119dcd0800d778e13880edb8a00d77a958a895214100d73a5d4c015dd4700d747ec0fad6249800d74fa5a7c90bdff00d1e558a5efaae3600d3f8533bda61ca400d5432b244fd705d00d90e94efe8fe9e800d75bf4c2abb2cc600d9260275831096300d776f7a319a2ed600d932a7fe405ec7400d77bbecda875eef00d927b19d1198fd700d7548c90d5a14b900d7c5f8d6127001400d56e9ff03a7da0700d361a2f8663d1f200cd78e6720646613⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨53,69230,0xd7008992db5529200d702f8cff97b5130000000000000000000d54318261ccea8a00d5545f6174684a00000000000000000000cfdfea29afdcc2500d19220ccd9ac01a00db93936f46365f300d761314a1c85f9f00db742953830e00700d740a331b04ddaa00db3eefa144e5a0200d704a433c827abe00d9e44b248084e2800d55f95cde488fb800d912ef7649f0d7400d309748241d181a00d31a10e4130d26900cb063a9780bd7110000000000000000000d5f384fa119c05f00d5f857934adfbd20000000000000000000d536df55c343eff00d547feeac568cdb0000000000000000000cf943a24934d42300d16a6eeec72bce500d9205d95feb68a800d759afc19dfaf2900d90abb90dfc3ac200d7395dcfad8889a00d7ca857e128a49c00d5fba643160afa600d75d99d9fbbef5d00d5531c2e2bd81b300d58db188f78d5d900d1ea15253b74fd700cf8dd7e99acd21500c95e378f55821b8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨50,76802,0xd3fda93596db5bd000000000000000000000000000000000000d317173a91e0a86000000000000000000000000000000000000cdce55ec5ec937300db0a7e24d6febfb00d5c20130467ebf900d9b982c9cd4f9ed00d56cd76d7a8a9dd00d94de749970830d00d50155bb7ce185100d7b7730a491e7b300d32582f9b94b02600d5a257b3f51f65b00cf594589497660000cf7eb7ce8117adf00c7353852779b5c9000000000000000000000000000000000000d3e05c4641ce305000000000000000000000000000000000000d1fe4284df5675c000000000000000000000000000000000000cd5e0e9f007d70300d77f771093ed16800d5b0010dc2143f100d73eed656449a7300d55c316a28d668e00d5e3f96afc697df00d3e540d59c6140600d5400e8b2953e2000d30d2f2fb8e433800d331b4ffc455fb300cf1c856cf5e722a00cd1127ab32c52f900c5829d4604213f0⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨179,82437,0xd57ae59bead4d5400d3922c4271895cc00d526142fa07108e00d32b15aa4c69bdd00d39ade0f24f6da700d175f75e73292d100d1ecf63ba2f7c7d00cf662e0b3c40d2600cf9ce9dafdf610500cb1b9683ffbf69b00c93f76568c746fc00c17bc5100e60c38⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨353,86848,0xcdde203951ae69900cdeb5bebd47ac2d00cdf40cdd28ff4e900cb5697c4aa5425700cb893de0384c4bf00cba619c97f1cc3900c39d04421f14be500c707192324f3c0500c75ee2859978ee000d58825216c6be2c00d13b3b3d393723500d51afdb81fb4c4b00cfb8975a0f4872800d367741101772df00cdf9f8b3d4af56500d1796b724107b6500cbb869e4018309200cdfd5a4203d318700c7949c6b976e43400c70ae95e53c12a400bda80aa9d6036ed00cddf49a004033bf00cdec855286cf95200cdf53643db5420f00cb57c290619527e00cb8a68abef8d4e600cba74495365dc6000c3a539f73237ee100c7087e5aeb06bce00c76047bd5f8bea900d3faba729a4f2f600d13be26866e31b000d36fbb12c8dc83900cfb984aad9f492a00d1d53d3273848ce00cdfb221a870428c00cff0f65e2d61db200cbb994afb8c40b900cd54f3ec581dc8100c79601a35d813fe00c551c8c784a55ef00bdad61957a8077a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨407,89935,0xcb36c35bf823cd900cb3ed0caa6f8b710000000000000000000c7c6e0b33f0de3d00c90210a9289108a0000000000000000000c15e01e318ac84400c362d79c65685e600d312ab5e7fdf94f00cdb3776236779fd00d17ee943468e68900cd259922b161aae00cfd594f8349b8d700cb4469996320f6d00cde3a569ca4d27600c9166d6f7da273200cb5449709593f1000c3f77c79fcdc70f00c347732db92f9fa00bb0a9555192cd320000000000000000000cb382110fbcbb1300cb4031eff89bde60000000000000000000c7c9049fdea842600c9032e99a8b127f0000000000000000000c15c8015a1bf10600c364490040d321900d163cd21201557700cdb54c3496b13dd00cff2d9fed72fa6a00cd26d5ea7c1d75700cf33185baa2088700cb45cd1673a649500cd3e714f29822ef00c91792f9af47fcb00c9c46ccbe63f49b00c3f9313491ed49b00c1b4f5310e8200b00b9e708ad0ef911c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,91413,0xc792a44962bf1ac000000000000000000000000000000000000c5360d946de0a6c000000000000000000000000000000000000bf2a972548a74c300cf68f101b0fce5700cb1c3aa45217a0c00cdef875a9cb0c2400c9797df55ca247200cd2b7803f22048500c79abc8f987813900cb30ca6f542d51e00c5579c95954117a00c7a55c965c992cc00c10b3e70887119f00bf8c7ac3fe31e6100b71bad3853886fc000000000000000000000000000000000000c794e77dbd68716000000000000000000000000000000000000c53779f278fb20a000000000000000000000000000000000000bf267087b8eb1cb00cdd4189d866b5ed00cb1df49481aa75400cd4322625e1974400c97bb8987044bcd00cb87fef53c6bb0600c79d06a4195661400c9917739975c6e000c5591f7cf4e36a600c717e6b99a7cb9c00c10a5628ff45bc600bf02986b696ba9e00b70048d8ccfa25e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨535,92348,0xcf0622758617d1d00c77119d617daf0300cd63d341b62edd900c5e3d79c88ff5e100cba6bc89bcfadc800c5014faa8ecd9d000c9a0bcdb05cfae100c194d1889c88f8400c70aee35a8d11a800bbf1aa13790753400bde4185117a4fb200b303bc748861090⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨772,93610,0xc11943ff8b1ed3c00c1225eefd2e91c800c12859d4a2ed53f00bd6243154a8274900bd9b8182441659b00bdbc1f6692e21c100b5d52435e8f149800b7e93ba0531e9d700b941a4eba80ae3100c922c00d267fcd500c3c57ec4e787bf700c78418e4080d17600c3237755e57e96200c5c0e302519219d00c12c6cd17c52ef600c3a7feec1b7f31b00bdd0d1f14f7524d00bff4d588df3a9d100b970c92da9fe26700b7e54cb59cb5d6800afa152bc8e7325b00c11943ff8b1ed3c00c1225eefd2e91c800c12859d4a2ed53f00bd6243154a8274900bd9b8182441659b00bdbc1f6692e21c100b5d52435e8f149800b7e93ba0531e9d700b941a4eba80ae3100c922c00d267fcd500c3c57ec4e787bf700c78418e4080d17600c3237755e57e96200c5c0e302519219d00c12c6cd17c52ef600c3a7feec1b7f31b00bdd0d1f14f7524d00bff4d588df3a9d100b970c92da9fe26700b7e54cb59cb5d6800afa152bc8e7325b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94505,0xbd4e6051b96bf5b00bd585aa222859730000000000000000000b9be50ddf8ccec200bb00739be55f71e0000000000000000000b3660f039f5920300b54ed11dbddcfc600c55907db15c1e5300c10bffe92489b3100c3c8a1c93206aef00bf55c869a9cd69d00c3070563c06a29f00bd5f4de8528d50b00bff94e08cc3f75d00bb16a0a4754684e00bd478abe2772b3700b5d3d67f8199a2200b53be7fa0f7ea4b00abed77867c2d6af0000000000000000000bd4e6051b96bf5b00bd585aa222859730000000000000000000b9be50ddf8ccec200bb00739be55f71e0000000000000000000b3660f039f5920300b54ed11dbddcfc600c55907db15c1e5300c10bffe92489b3100c3c8a1c93206aef00bf55c869a9cd69d00c3070563c06a29f00bd5f4de8528d50b00bff94e08cc3f75d00bb16a0a4754684e00bd478abe2772b3700b5d3d67f8199a2200b53be7fa0f7ea4b00abed77867c2d6af⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨477,94508,0xb999b81c8810598000000000000000000000000000000000000b72a44bd5aa3cec000000000000000000000000000000000000b127f4a8788ca4e00c19653ebf76133d00bd3b9a578eea5a200c10d5feb649173900bb93d6f79f4b2d000bf3867df06b1c6f00b9a2f36ad6b1a5500bd3047dd09417fc00b74d8640c21c5eb00b9927890ab82ed400b1f979cc028cc6e00b17511c900aac7400a90bcb80063ad8e000000000000000000000000000000000000b999b81c8810598000000000000000000000000000000000000b72a44bd5aa3cec000000000000000000000000000000000000b127f4a8788ca4e00c19653ebf76133d00bd3b9a578eea5a200c10d5feb649173900bb93d6f79f4b2d000bf3867df06b1c6f00b9a2f36ad6b1a5500bd3047dd09417fc00b74d8640c21c5eb00b9927890ab82ed400b1f979cc028cc6e00b17511c900aac7400a90bcb80063ad8e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨581,94340,0xbde1804a2c3d06200b976450ff97a04200bd3f9dcc06c4feb00b7df5c14c64bd3f00bb722c950eb998600b5ef03fdfa4f13900b963ecdbfd7253b00b37a6b40c0bd9ca00b5c025f0898212800addcc8db76b65fa00ad94ee709c4daf700a3f9f45a9c2a315⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨324,100235,0xb334edf03d5702800b33eef98bc0396400b34582053bcf12700af6e94b55fd9a9a00afa90fd85dccd5200afca6231d27c16d74a7ba9bf987fb8d800a9dae3bd9c1b5ca00ab3a9788069d2df00bba345f6476970b00b71dec84378545800bb0531de131dbac00b556f9c0d8243f600b919ec7263d2f5800b349fc3e9960cca00b5f23f16261ff3700afdf873f9cc5af600b316b6cd13be5b400ab69ce7cfed219c00ab02285c27dd66300a16d4f61250c2a3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨302,101321,0xaf73477f452c78100af7e3d98f8176d40000000000000000000abd3295ddf6c66100ad0bc7e859f97040000000000000000000a566c3e0c4a692e00a7472139e6d664a00b7f963e9f91784c00b35471ff13663fc00b738133d7544f8d00b1954de1bf0e00000b54ff8c04b01b0500af85e046a540f4d00b32e61ff6e1144e00ad228dfe94551f300af70f9e2a7dfef000a7caeefd44c8ad100a7571ece2622f82009dd0c7bbb632054⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨364,101504,0xabcd5253cb3658a000000000000000000000000000000000000a93b2b48dc9f61b000000000000000000000000000000000000a32b2f623f4c29e00b531214e3ad710900af97ce68ebc39cc00b378e31a6d97f7000ade65d5e22c4d2200b197d6aa01e989c00abd7867e1e5153e00af73376732406cb00a95f9b23c56d54f00abcbdda5a7a1e5c00a3f3b33696bb2e600a39b9e4e5c6727f009b01e92f23345fb⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨436,101695,0xb17651fd7759da700abef8c05e01b80a00afcd3aa460047ce00ab26b1a9389278700adf09be8778c7ec00a91b66fd3042b9c00abbc8317d2b578d00a594b3b49feca4900a9058ca6ce65f4f009fe7eef819a5507009fcf53a447bfb990095ff2d42fadf11f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,102725,0xa537deba1e8dcfc00a541e605413b8c500a5487c253d3747000a16de8874a8032200a1a722bc7d6d5e700a1c7be398e5e1dc7499c68a75bdb0904009bdc4ba4021fb25009d39ab5b9af6a3b00adce745094594e800a92daf351732bc200ad1954f52c756f200a76181aa33a7cf400ab28eefd8134d4100a54cf8e41eb11dc00a901618b36ab41400a1dc6f3de1e989100a51d6a5d2da9a50009d67e3a4c8f5ec2009d1329e0d4f46e200937d97625abb3a5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨267,103484,0xa17b7055f44f0d000a18679fe7faab8400000000000000000009ddaa56e062334c009f0f13fed5dbc290000000000000000000977858c222ce1a500994f5394fbf5d4000ab17287eedf660c00a56896909d6e4e500a951d66e0645e9800a3a4e184d2bf55b00a76513134c4d6e500a18e2a17774084800a53c9b46c85948a009f258be59a6c0cc00a17fd3bb022e1f60099d16dc3cdc9bb7009975746057a70d8008fef49b13ce4efc⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨328,103422,0x9dde3b60e1b00380000000000000000000000000000000000009b454d1d5efdd01000000000000000000000000000000000000953eb46fcdc0a3f00a75382f868e0b1800a1b3d5bf33f726400a59bf0f3db560e9009ffeec054a1b12400a3b6d568596f688009de89838f04090900a18a8dcf6fb0d15009b699be70171718009de6a67574485440097041a7356afce40095ca98e4542c995008d18a0c2a87d9fd⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103437,0xa3a4bc9f506242b009f0be8f8bd4549700a1fe24b37fa9f47009d39c64b87faa8800a10ee4d0c73e2d4009b2a4dc8087db79009de02e84e662dc60097a8753d8bc3603009b1a6f389cc524600930635b6c7a5bbd009305a327986896200890840ff1941d58⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104025,0x97427275568d3f000974c8d8501b73b20097534bfe805b77e0093771c6d5872a4d0093b1008b29a718d0093d1baa9658b972008b3fef1f08c60af008dce1dd4898a9b1008f32bfd533870e3009ff736d015aaa30009b3f2bf20d695f5009f2de4b012dbdfb009970ea84ad7c1f9009d3abd415fddc75009757c351d75e1c4009b0dbc33723c3930093e64be6cecbbec009727507e0dd9164008f62c18dc6e88cd008d628039bd7d8cf00811d20c12cd7e97⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104614,0x936986e321448dc009374a6a05b0fe7b00000000000000000008fabe6cf7b8f648008feff544edb352800000000000000000008714c2fe5a55c4c0089e07db22a32675009d19d8482414f03009764421f1096d2e009b506f41c842edb009599eb97ba7471f00995ddbdd77ae4cb00937c497e9bdbc4500972eff35b1de46d00910e4a5e6d5983100935af72a96ccab1008b720e2d640b69200858bd8a7e7a074f007956c93ce302adb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104836,0x8f97088a5e9fbaf0000000000000000000000000000000000008bf0abe8722a8a2000000000000000000000000000000000000831575619f838e6009938ae6e2271e4900938adaed37f24f30097743cfa71696b20091c501f7fffc31000958154ff91e8cfa008fa0dc1072718200093499b8ba84e256008d1b68b282a239f008f6796a0aa3e5ad008718b111b126b42007d3b3694dee5fcf00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105651,0x9555ad9e0f7941b008fae1223b666fd7009392264c9b98125008de642a5fa167d80091966e6543f363f008baf470afc90518008f48865f225519c008902d41ff6cc493008b2eb8386751cd0007f4275121b3748c0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108018,0x8765d7f0e5a05a2008779c8abfeb5a0400878512fcad895c8008305d642f7e9cc200835e05fd77515a60083897071cc948cc00758e71140a5bf9b0079e73bff1052153007b4d81638d5024d0091649f024c5e0d4008bbcaea09c2c01c008f9746a39575b570089e436dce81fc19008d8467270aff0f900878cc4639eef80c008b17dcd6c1a68700083a4de057a09476008569c940dc44f7d007b82a59353a425c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111260,0x83385a2423462c300834942b0eaa816100000000000000000007d9eea2e1eaca0a007f2092bbf549f760000000000000000000712c1f895c2d8140075f66bbce43db7f008d562139af543620087a537add8b9d03008b79edebe82ce690085b993e3515eb51008958ac837d99910008354771a9c7e6a10085dc311c500905c007f52834e55f230b00814b7b9f1c16dd800778eb2b556923420000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113882,0x7f0e9344d32b75f000000000000000000000000000000000000798500cede55d880000000000000000000000000000000000006d357a47bb0e018008932486b3eb6bda00837544a653c8e9c00874a240457f147b00817cf14365558a400852466fd665fd06007f1ad941f1a7f5300818ac86d4febe9f007b083807b7d6daf007d233d0320e3fa800732c50f8cf4f14e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115834,0x85053a034cc53f2007f3bf9de9b2974200831461ebecb0145007d3bc2e46a30a14007fdd1011de14e160079c3b534fb5d007007d35c5ea2b9570a00756ceaea3c2c3560077b592c0505cfb0006971f932fb0325f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3419542906989822006672900123495923173932513015738888954759637660

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
