import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,66,29⟩
def factors := Factors.ofNum 4265 5142 4425

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d342fc2fd453a9c000000000000000000000000000000000000d542fc2fd453a9c000000000000000000000000000000000000d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨48,65538,0xd574eac879b49a900d54702071eec46400d5f1b889f51d0d200d5b48fb4e92379c00d74bb2c8714f40a00d7217f0a7921ec800d7b89ab33e29d7500d77abadf1a0365700d91dda3ecea9afd00d7c6422fec59a0c00d91ec203b4a595500d31a6837ebfaedd⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨40,65538,0xd77aed4d3bfffea00d77d7ced146cbc900d77f2b857d5859a00d7410728d76816c00d74e6aaa3539b6c00d7560b9c53eaae000d31cc8ae263ce9500d50fef48cf5955a00d5563e8286e967800db7d7ef8d9785b000d75ea5fa62e631100db9e6551c52f33000d77a65af881a17e00dbb05e7f759730a00d78050e2179917f00dba18294fb9701d00d75ae2e148e3fd700db448ad4d4b120d00d581462f86d705900d72dcee1f80123700cde542f7614a76700d77649238f1aa6800d778d8c3678764600d77a875bd07301700d73c8ca991e4b6500d749f02aefb656500d751911d0e674d900d30eb7f746ecb8f00d508e6ed5fb13d700d54f362717414f600d908660171455f400d75a9bf191b282d00d91f973a27f8c8d00d775f9917e07aa500d92c8a1e273a92600d77bacb86ab3bfd00d922f0308407fc600d756686203609cf00d7c3d72d81df32b00d57a3dd4172eed700d38dd0e6df8b7f900cdc6861e7c00a41⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨46,69068,0xd707741e7595d8f00d709e3751a279530000000000000000000d5519c1ab7041f000d562f1a348b2e4f0000000000000000000d119a3ff6c4490d00d1bf3d66e12000900db997a77ef15d0e00d766a6b433b4d0b00db7adf60410566600d746d4d5093cb1b00db467ff9b7f2ae700d70b8ee0f4d4e8200d9f4cd252ac18aa00d56e30581394d5a00d922ee74831a26000d320ea4e7b6516300d35b86aafba7ef300cb5aefaf8818c630000000000000000000d5fec234006577800d701c9922b1649c0000000000000000000d542c4ad6509be100d553ec40d093dc20000000000000000000cfd3a92e310445100d18d4374280fba200d91e925461307d300d75dd58fdebb3e800d909f12345d228c00d73e40aab92bd1c00d7cbaabab0897af00d703704ffc2d04b00d761f541c53a7f200d55f0dcbdd9773400d59be2ad04889e000d30743a4096688900cfdf86326fc160000c9ba1cbaefbbe4e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨44,76496,0xd50ea714a8aefe8000000000000000000000000000000000000d33032aa6af3460000000000000000000000000000000000000cf1b40c16424d8900db1513ac10f509e00d5d4ad7ebfa0aeb00d9cddaba7fc3d7900d57e9cabc7d0cc600d960aadc1a7301800d511362cf12d7f800d7d7c23d8df961100d33f02115b561c800d5d0fd48afb455900cf93383f691360100cff9127663ad19200c7b6a554ae9193d000000000000000000000000000000000000d3f8dbd4b6071e6000000000000000000000000000000000000d311b0fbfaea624000000000000000000000000000000000000cda08a9a71311a800d78670c9ec1b64600d5bed77b2efeea300d746abb064d966500d56a376de1e158f00d5f4705d2fb09ea00d3fdd6b9f32442800d550443fc9f517c00d3200f3e7c75bce00d34c534515b2eef00cf4282565759ca100cd5fc93447243a100c70302785ec8277⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨167,81978,0xd58d0676271a50600d3aa1beb38429eb00d536f18c027e55800d33f697b03ec64900d3b8973ba519a2100d194f5e5780ccda00d30e833442ada6600cf8e504d71d3ce200cfdb761d84a2fac00cb5a971ea128f5500c9b817ed25cdb8700c31338810452292⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨369,86197,0xcf0d3b9ce6a7b8c00cf1465d8ed5ede900cf191a8526255ec00cb934ebf08e49ad00cbcba1b2a88282f00cbebb96b7972e7200c50e764f79624dd00c74ce880122536100c7b8329bc386be200d5aab402840082000d1580ab9a42104300d536c80f9939fa300cfe5fb64ee4089300d3906cb52a0af0200cf1c4f416def6a600d1ae7c2fc8741c400cd000b6943225fa00cf31ecc8b86c7fc00c7f9dc1861f9e7600c7776055b4b4fac00bf2eea1dc8d585a00cf0de3e735ee49b00cf150e233ca56f900cf19c2cf756befa00cb94a9df6c1518400cbccfcd30bb300600cbed148bdca364800c511f11c15ae03400c74ea5e6604b10d00c7b9f00211ac98e00d51063a53e3e3a200d158c3c09d6a18800d38eeb0b8c9dda700cfe7044626ad81600d3021a3ac3b973f00cf1cf78bbd35fb500d117b04606ccfc200cd00b8f974ba9e500cd931b60dec480b00c7fb997eb01fc2100c5d2fe398605a3100bf32a13a50175ad⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨425,89091,0xcb6c665f168875200cb755bf6fd290300000000000000000000c917012ab40668c00c939f5197d2a0170000000000000000000c1d529968cfadf600c3ce0159d40b34800d335380b83080f400cdec1fe16afdec700d1b3fcfa35beba500cd501f8f9bfa9d500d10fe244ccb8e7700cb7b954b0e9387500cf1f24c9343dee200c9512b5a9844ee000cba5b80bcdebfeb00c542e826ac655d200c3c9471fb6548b000bb84927a283bec50000000000000000000cb6df4754b50c6300cb76edf178668bf0000000000000000000c9183197e40562e00c93b3370d3a14dd0000000000000000000c1d685ff87b95a500c3cf38bf204111e00d18bb3fac64721c00cdee33f56bea8f100d1187d50a2e8af300cd5188443413b8600cf5f1f99f99f1e000cb7d29ec4b429f700cd75274086faf3100c9527286586b7da00cb14443d57a45e500c543add46f8713800c32640bf38280a800bb5f63b5b1b9db3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨476,90471,0xc7ea24b79b5800f000000000000000000000000000000000000c5883d8779aac32000000000000000000000000000000000000bf9bdef5a57751900cfa5de97d9f1f9b00cb4da136d2c3e2f00cf251e9eb5e65ad00c9c1312b5df26bf00cd6865e16658f1a00c7f3718bccf2f1f00cb77803352b65ba00c5af87518b596ac00c90d382667d0faa00c164582c30ef4df00c11f821ae608da400b7ab5c79d3705cb000000000000000000000000000000000000c7eca2d91481503000000000000000000000000000000000000c5898d4f7e0c7d0000000000000000000000000000000000000bf962270b48638000cf0e38ff80badfb00cb4f9c37be095ad00cd798ad58378f8b00c9c3ba198b06f5400cbd1cf0d5ea7e8c00c7f5f77e9e5ed2f00c9e834c3d8e749700c5b0f093b8990d600c760b339f23304900c161d7ba223643200bf6c14afa90de3b00b77dfa869e7b9ab⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨514,91421,0xcf3a77aa146947500c7c2561dab26dea00cdafe9f324c7faf00c72afda6a545ce100cd04cd1d65356c400c5448990afafa3600cb06fbd8e96269800c307b98c1ea0a7800c75dcabc779435400bd5e73c77f89dc500bf67a6aa5e5388000b39b8006af5a1f3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,92706,0xc17095c7563f31200c17c11b52e2701700c1839c91ae23fd700bde36a192c6da9e00bf16ffe262e8d0f00bf2c3f8a6e6eaf200b758e9443b3bae000b964bb1a8d69c4600b9d137422c56bb500c96e11c48fa090400c51ea58678e1acf00c7ee37749f57f4d00c375381780c9a1e00c72284706c5479100c188c00d4ce04f500c51906a2f1a7cae00bf39bb5a064318800c15b72d0c201f9200bb09ce06302372d00b974bd496c41a1100b15285c0884c7e700c17095c7563f31200c17c11b52e2701700c1839c91ae23fd700bde36a192c6da9e00bf16ffe262e8d0f00bf2c3f8a6e6eaf200b758e9443b3bae000b964bb1a8d69c4600b9d137422c56bb500c96e11c48fa090400c51ea58678e1acf00c7ee37749f57f4d00c375381780c9a1e00c72284706c5479100c188c00d4ce04f500c51906a2f1a7cae00bf39bb5a064318800c15b72d0c201f9200bb09ce06302372d00b974bd496c41a1100b15285c0884c7e7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨411,93580,0xbdc630a348718be00bdd3183459d3f630000000000000000000bb3c27e93ef90bd00bb686914905cda30000000000000000000b51403ae47fb1ff00b5f64f40f3262e500c5c1f9bd234d21100c15ef58dcfa812000c52d343e716512900bfc57485509006500c360c9aafde10d600bddc14236eb72d700c15af8d8d4c997800bb85dc0af5de32900bdd42cc263d2c6100b759fa9367e1d8c00b5fbf145a95c99a00ad9b3aba2f0a6c70000000000000000000bdc630a348718be00bdd3183459d3f630000000000000000000bb3c27e93ef90bd00bb686914905cda30000000000000000000b51403ae47fb1ff00b5f64f40f3262e500c5c1f9bd234d21100c15ef58dcfa812000c52d343e716512900bfc57485509006500c360c9aafde10d600bddc14236eb72d700c15af8d8d4c997800bb85dc0af5de32900bdd42cc263d2c6100b759fa9367e1d8c00b5fbf145a95c99a00ad9b3aba2f0a6c7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨481,93566,0xbb20011cc6e0ccf000000000000000000000000000000000000b7b3591c49a8ea1000000000000000000000000000000000000b1d4eee09f5b48500c312945d4b882ba00bdac56305497e1400c170521e8c6fea900bd15a9b090f377d00bfb23d8a8ce716e00bb262533c7e69ae00bdb09382009ffd900b7e3345912beefe00bb28700a10cce6300b38424d9ed01fbe00b3365e85059b1c500a9cffea954329f8000000000000000000000000000000000000bb20011cc6e0ccf000000000000000000000000000000000000b7b3591c49a8ea1000000000000000000000000000000000000b1d4eee09f5b48500c312945d4b882ba00bdac56305497e1400c170521e8c6fea900bd15a9b090f377d00bfb23d8a8ce716e00bb262533c7e69ae00bdb09382009ffd900b7e3345912beefe00bb28700a10cce6300b38424d9ed01fbe00b3365e85059b1c500a9cffea954329f8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨576,93412,0xbf512a61812c12700bb0729f9dfe615300bdc4bf009e0894700b955677ba787f1a00bd0a6b39e6dbf0b00b767dcf782e1daa00bb05ed48146ddd100b51c6bca9f5829800b7562d05ee2189500af82076eb406bc200af5e0214001bac700a5cda7c977c3572⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨339,99046,0xb3ce9d0a4dcdeae00b3dcfd5ed8d805d00b3e66e8192211d500b11e4265d46a36c00b149dd96f06379200b162b639590ea5f82a97a97f8aab272b00ab8b8f3d8c71be500ad03fe773d5a41600bd2ba5c458ad53400b79aefb6816f98700bb7a6ed590380d700b5f4702f739f9b400b9a02e01ebbefbf00b3ecdd48d248dc500b77974f8545e5fb00b1727a745c095a000b3ba471804ecb6900ad2a11d3ec05add00abc6681fdcc5cdf00a354af42bfee5d8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨317,100205,0xb1208a3c3176c8000b128a191a46a8e40000000000000000000ad7ab379d1d7dbf00adaebd3fab93a660000000000000000000a738e03aaca7bbe00a918b3b4b42189c00b977e5807b3a62000b3fcdad2f70e22a00b7d62b18571962500b33340fbd22925800b701a172f6ce88c00b12e43929a4ba9600b3db3824525743b00add15be2191628e00b12db5e0ee320e100a9842e1bbedd06e00a936dfaad029526009fbbbab6e1a175c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨377,100441,0xad733d69e194d57000000000000000000000000000000000000ab0734f762a0660000000000000000000000000000000000000a50d601b5f9d27a00b5d7ca2e76fa05100b13c9737073f7b900b526e8f0cbd189b00af7eb975a995d6800b344894ab94eac100ad7afffd635c8f100b12e2480a8fec5200ab238528ba4714500ad83bc824ec798a00a5b711cfc718ae000a58783786f4312c009bfda97743be0e4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨453,100696,0xb32c55fed3d4fbc00ad8f04c955d0fc300b176480811073a200abe0a646eb99a7d00af996ee99396f2e00a9d7aea726cb5e600ad769acee33b0d700a75bf740351f8fa00a9c90e76aeea46c00a1c0f253c4e71d400a1c725abd7a41ae009906fe882d50572⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨315,101768,0xa70d194791edd3700a71571b970358ba00a71aece155120d500a347449db3f930b00a37878f9c59fce600a3948235a4ed476829bb705b9ca0b44f009dc1d6b1fcbc20e009f2668188fe99af00af8071c958a775600a9f70c08a77aa2100add8d9df40cfc5f00a92a60bb23b707a00abfaeb00158e36400a71ea8d743c37a600a9c14887bba5c1500a3a64c9ff2fdfd500a70331587c72dc6009f50eef53d11c19009f10aa5cf9cb26d00958c34660d3d048⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨291,102577,0xa352291df5740cf00a35b9134cf2fa6500000000000000000009fb623b8a2be1c2009ff1332c02818ab0000000000000000000996ffd82d29f767009b442187321651500abe0bd36ec1946e00a7371f8f04bf21900ab25e1f6367045a00a56f61b684171fa00a93b367a328dc3e00a3621d99e7ae79500a71d402fc5e2cdd00a10c3d89325576500a365856a1afd0f5009bbcee61854fa8a009b79d19646de0d00093051c5e207647d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨350,102584,0x9fb739d13013b500000000000000000000000000000000000009d33e485711a123000000000000000000000000000000000000973fd16db90853100a92e9518523e80200a384e3e26f8136200a7729c7eedcda6b00a1ccc915f14cf5d00a590282ca035170009fc04a4ca5e394700a36e69907f6bafe009d543d159c10b32009fd10e4763c78e90099004eb1cbb97a40097e246ee0175579008f308768739f8b5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102688,0xa583a1fc32dff1b009fedcdf37af7a0600a3d9ffb1df3dc49009f23f730366201e00a1fd9be2e7ea33e009d1a05806fbf60f009fcb7d99e8f523a00999bcda006cf003009d161d6042f28b300950c4962a1effcb00951b9c8f8b982e6008b288501a42fbe4⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103329,0x9948b247ac8e32b0099524021a40c5ca009958a05ea450fe80095954f3594e8bc80095cd797af5c3db50095ed39d065121fd008f0ca37bc51e8fb009120e5311590ea800916e572dd2ea44800a1ec48053f607c2009d38c726331219b00a12a63d0f59b947009b6de093161b7cd009f3c40419858c3e00995cd949fc88ecf009d161b0d8c55fe90097009709cde77ec0099426b7e0b6699200919f75b865b6dba00913f101c8eba1060087be22965742fd4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103553,0x958fc9b73981c5700959ad68bf54811200000000000000000009300c41fafb031f0093235b99909154b00000000000000000008b5292be5a12cd0008d674a7b7e92a8b009f276d10b8130c7009976751e1aadab1009d6551f18a356ca0097b58d853b0c995009b7bb7650a111510095a2692071d99380099549004ca724f6009339feea6f59b390095a55c6021666c3008df59d06f195e25008d253a8ef17526f007fd1847eee3159f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103375,0x91db8f445894c180000000000000000000000000000000000008f3d749c02ec18b0000000000000000000000000000000000008779405968e326b009b5688fdaf2526b0095b1f90b30d1c5100999f198fd57ceb10093fc6abc5eb46850097ba1147bf751c50091e5ec3cfc1560900958bf61b509df1b008f62fde3caafa4d0091d9a78603ca4d00089b81a19683b32200854aa77dd5e520f00794c49de502b6aa⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103784,0x978ae9cd79a69f50091f3793d3a09e270095daeb0625a1c8f00912191b2c9dbe500093f050aa9eff612008f0ca9423949cce0091a79691823b82d008b61c673be5f291008db6dc5faaa2d6c0083bc3189f2223a0007d329724be98e0b00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105777,0x89e6842feb056140089ff5c18b895d27008b06b68c87be4f80085a43d53855a40000870e6346a9fe8f600872c0f124a0907a007b126e991e55f8d007f4f96d1eb2f248007fcb699f4cec88c0093b66a55d23bd0c008f130c086412314009300c9cf05cf9d4008d34a61ec6f3850008ffe4f17cbe445f008b0b815fa26e72a008d8b8f3918e40aa00873ecdbaa34694c00894040df3f32b4a00810a4ee01d6b3530000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108492,0x85d3e13869760f80085ea01f0321032d0000000000000000000818ac24c596ee5d0081fed8303ce3ea80000000000000000000759d6d7bcc10de1007b5a0c8dba6d78b008fc362fd7a442d0008b1827e13231c87008f011b075441c68008930bb07adec2b1008bed767addeecfd0085f8b0e0f6935830089751ddbdbfe13d00832332e36e0dc48008547ed181923ba4007d129bcd3c4d8160000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110391,0x81c37f83c3e09450000000000000000000000000000000000007da16410fe065bc00000000000000000000000000000000000071aa504e7c65676008bb77509dea811f00870eba0d8498d6e0089ebfeb3d1ce795008521273277e1d940087cfa6bfd435dc80081d49c80df8a4c800855b2d747ef6961007f052ab84df5c6400813b14417d0181e00779db19503f6b870000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111663,0x879d8ee9b7758870081fb05d049495bf0085c92032a050b4b00810ae1d78cb56320083a6a73d12ccdee007da4831b815d51a0081312351a61a3190079a10f2ecaa983b007bf5f5604dde7b4006dfda5f2f3b057b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2349490255808099505119122574804794156621773189944345439915308269

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
