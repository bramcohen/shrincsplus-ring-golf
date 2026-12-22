import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,70,28⟩
def factors := Factors.ofNum 4257 5089 4409

private def p28 : Recipe := ⟨0,65537,0xcf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨34,65538,0xd7135dd838642f600d71412d39359dc300d71489b0af400d500d7530cdb1a27e9800d758b34c87ac3bf00d75beb7664e78e100d73153b4e04ec1f00d75ee7e1205087500d777a4cb1baeb7300d94db62fd881c4a00d54382d0046c6b200d9b80e035c5981f00d5aa3f453a2036400db1feb240b040e200d714daabd52d49800db739f8e2197f0300d75df672753ca7c00dbcc983f4bab9bb00d786c896e6e15bc00dbbe4d39aa5ac0300d1cc2f6ee52a48800d70fcbc01388b1700d71080bb6e7e5e400d710f7988a648f800d74e5dd3371b2c300d7540444a49f7ea00d7573c6e81dad0b00d72b4a827d6b02a00d758deaebd6cc7f00d7719b98b8caf7d00d5c49601b974c0200d53f7b24941fba900d72a75e888daead00d5a4dcf76e9502400d7868b3de4ae87700d7114893b051cba00d7f7b1186c3b0b600d759476a922fea700d93622fdaed44e200d780bf6483fd9c700d918b4b2d678f0f00d18fc0aa0003842⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨54,65538,0xd7558421af5407200d7572ceef6f33c30000000000000000000d72438dcb1b6b6100d72bf5b8540fb170000000000000000000d3b3b5225af16a000d51e4b20cc9c84300db629bf6eea77c700d7448edd737f12900db7bb5f3605410800d75907dd3b4a97200db85ea1abda572800d7584f1b1a46b7300db7283f01f5090000d730ebf437c525000db1d269711a078500d54d52d3311c05b00d730ca161d16e6e00cf9a70bf0f037590000000000000000000d74aa3e5d8ad3f400d74c476a455a4ed0000000000000000000d717e3f1f1673e700d71f88c57508f3d0000000000000000000d37c13b710b5a9c00d5018c71f404eba00d7e6e40470c110e00d73bf0a48e532e300d905117846a0d1900d74f5238e968bc600d90c885c866757300d74d65fcb7b997600d7ff9fd9d6d8fc600d7246fc16e9237c00d789303a76bab1d00d5300280104df1e00d3930d433701da400cd9d7f47e175df8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨43,69798,0xd5d911ef558b395000000000000000000000000000000000000d53e033364e70b7000000000000000000000000000000000000d1b316bda83290a00db7050817b7067200d741e38e4cdebe100db52d845674494900d723b5d18c133e400db22dec5ea4e2bf00d5dc1704c8e92af00d9bf543ec54add100d548392a3cadfa800d90bb21fb5ac50300d314b00435189a200d3e5e809e4f93d800cba6a32a485c7c2000000000000000000000000000000000000d5b57f559e14ef5000000000000000000000000000000000000d51a4463187bb82000000000000000000000000000000000000d13921a8c698e3a00d7fe6e71e11b23700d73137d0d9b932000d7d6f87e966dcd500d71258ee743103c00d7955d36fa06ff700d5b86d6f9d84d9800d738cddaf56d77400d524216c53262c800d5762e85f92513300d1a9202242ebc4b00d142fb8f160621100c9c22ea843bbb34⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨168,77054,0xd75216f84b998b500d5733ab3d00fdf300d71bafa5a8f4bd300d52a7dda18dbd1300d5b5aec058b931c00d39f8d7c1dc17a700d52ad7d5911293800d1cf9f6e0ce2e7200d33253faa52e62700cf004dcfc2d320500cd769b48cf1fe6400c5f3e89399e4a1a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨395,82375,0xd13b7815e84f09900d142d24bd82255300d147a67a79400c800cf0a565a36b9d3f00cf2b1dec27a0e2100cf3dcb531ad57ea00c7a17c2fa58b18e00c9f51b851d57eb500cb49e4fadffbba500d7ad4f9e0c10ac200d3604f7a66b71cb00d7487b01ae65cb800d3067b23b39f21500d5c2aa7b58c654900d14af0ae57f0f8000d506cc1cbe9725d00cf49a56e549748400d1a8b84c8ae886200cb7a739d9bad3e600cb3b58365bed72e00c1f84127db5c42b00d1391589f17d86700d1406fbfe150d2100d14543ee826e89600cf07a45cf19a83300cf286beee28191500cf3b1955d5b62de00c7912262ce340bf00c9ecee9eb1ac64d00cb45ce87aa25f7000d52cfb62ce4faeb00d35dfb49267d13b00d3cec8958cf601400d304b956e8d395000d33eaa203c4f32900d1488e22611f74e00d17614e25b37e7800cf46f3710f77f7600cf311989729a8f800cb765d2a65d77b300c7aa96a87ce8b6300c1e40b6ddce0d80⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨452,85982,0xcdd4e18e220373c00cddefb2b23ac2d30000000000000000000cb89d85d75445ac00cbb5106284e34490000000000000000000c56af8efec9059e00c75f030bdd7d80200d560394f9fb590f00d11c4e0753bf2b800d5023794197415900cf954908a59d95300d3529e38d32904700cde5fc4069913d900d17ca8379967ac400cbd1b0c11198e3300cf2ff94d7c1f93900c7e7c304c78ca2e00c76f7c82c55c9b200bf3ee051c92b74f0000000000000000000cdcccc023b65a9700cdd6d780d03a03c0000000000000000000cb8051c3ac0ec5700cbab5277a37488f0000000000000000000c54b9273882beef00c74e0d7a9f8bcbe00d1ef599e1ffa3c300d118511ac47c26000d16cf0e163d3e7e00cf8f49890b820cb00cfe0293653605dc00cdddcef79a5050200cf0f5b9a7ed54c100cbc7cfbc10b6db800cbb403c1f4d786e00c7d6082fa487b1600c3fc6a4cf8a534e00bf085cb332d2e1b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨485,88069,0xcb50a086370d882000000000000000000000000000000000000c91e918d7cbf8b7000000000000000000000000000000000000c341a0f9d285db700d3089c9b5e75ef400cda7477a071c0f100d17b00648cf88cc00cd2670847d4fbbb00cfe3e72342cbfe600cb5653a3a82c29200cf0774f5aff1b4200c93819e2a604d4800cb8e7f6c8cbe7ff00c5118e6588706a200c3cfc0177b0366e00bb606e4df4f3d4d000000000000000000000000000000000000cb463c6a57ba76e000000000000000000000000000000000000c9123313b22ff50000000000000000000000000000000000000c31a3a83bfa64cc00cf74bdd839e717600cd9d35abd85e84b00cf0c49c13c7b3c900cd1ecdea21e49d300cd57ad56959e82800cb4bdc6c636f90e00cb785188ac4254900c92b6985bf923f700c91e77a414b1eeb00c3f754ff610cd8b00c14259e240e1b6d00bb15cd4440f2484⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨414,89764,0xcd0931aef4e417f00cb1f7d5c07dffda00cb7655a0628938600c9856300ee3e88100c9d22b14446516000c7b0622fb17b25600c7e81747f94269200c56697be18b873d00c55456d1f120ba600bfce0ed1e1d996800bd867b7cba1ee5400b5f5da7a399e98c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,91784,0xc3f04844f24a7dd00c3ff95289e276c200c504d0d46c23a7500c141e3d7837c7df00c17498e55bfc23e00c1917d52cdee6b48ab98c1dc8845a73000bbc247df1739e0500bd28a83273213b300cbe29978f17fcb700c77b6b479c2d6eb00cb48b41ac32ba9c00c5f27937c39f29c00c98582b3b3da7c200c5083d24c22802e00c77958c44181a5700c1a3d2d4c541cd400c3c8f9087af220500bd546d0160e636300bbba4aee9d139ee00b37b864e494848800c3fb41540b618c700c505471bdb9f3d500c50a4d5bf8af2e800c14be9d2e4496d900c17e9ee0bcc913700c19b834e2ebb5ad8ab9c82187b605c4700bbd6b19b9ea24d000bd32dd10b6d571900cdf509e61879f5600c782879a3607b4600cd55433c68f0acb00c5fbed21ace434e00cb94649a2191ad100c50db9ac4eb38a300c987c3b0812261a00c1add8d0260ebcd00c5da6ecc55e4b0800bd5ea1dfa49a6c800bdcb311b8b0406e00b39b5d3840d680c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨624,93330,0xc13073e820d340f00c1391c05ba73cc00000000000000000000bda0e1d5438118300bddc8386f66ee1c0000000000000000000b759ba67da8479900b941e1ccbfb754800c92dbd2d93da2fb00c3d738a169e3f8e00c794ae9feb1b90d00c330c2ae7bb078f00c5d9ad2094c2bf800c13f22a5597edcf00c3cebfc769a9c2d00bf021b29ca7910700c131f96a2cd415300b9bd037973dfaaf00b93c671e98b40b400aff48896dd773630000000000000000000c13f32956275b0900c147fb2dc5cfdfa0000000000000000000bdbd60071aff69400bdf9cf7019e2f380000000000000000000b7a5796b73cc41e00b967de481186b3900cb39448ff9a85de00c3e9d1282a4236300c9a424ebf74f36600c33d614ff29df8300c7ebc645fb71d0600c14e17ee340dbd100c5e06e0b402b47600bf1102637ae0d0d00c33daa39c35a8fb00b9e4ec8156797b400bb487def3bf9ac500b13e7b0196e7cd2⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨704,93702,0xbd7f8a17f7870b4000000000000000000000000000000000000bb1e259b2f74f13000000000000000000000000000000000000b52f658f544d5a600c5713e5dcc0adfc00c11fd78e45fa92100c3ee3840bc172b200bf741703bf567d400c3220eb80d6edef00bd87c65d150b43b00c11ea3df110a57200bb3e283e58f634800bd839df79620a4600b5f81ddb6790eb000b592f4e736f20c500ad1fb9806531de8000000000000000000000000000000000000bd9ec8bfc8f6777000000000000000000000000000000000000bb3dd2e1249a24c000000000000000000000000000000000000b5823d6e5c5d1ae00c77f5a07d17eaa200c13287b08e0f29100c7008d2b7aa376e00bf8e073ad7b3a3e00c52d23d805b243600bda74d641668de900c3299791eee904200bb5ed8e74a7a04c00bf926d58b3d513b00b7291d0e0b88beb00b7a25a52ac837be00ad8d33e4bb3096b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨779,93675,0xc3d51be26d8c2ee00bd82aaa1d280d0300c339f731a2babcb00bbf7d9631c9cac700c16fe3f21a6b73b00bb0c86a678bef8400bf67a6c6349243700b7b47f3e64d8fc100bbd2ef17d0de75a00b34d3a38468aa7d00b3ddca9d3bae24000a9bddeb5a5a083f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨480,98419,0xb765e3c4c6f52c200b7708e910aee3e000b777901397c2b1c00b3d3e44be2489d000b50b480a7a4c2fe00b51e46895cddd808aad6476624ab172400af613cad09e57d700afcc71cbe618fff00bfbf4ffe532409800bb32f7b860d600700bf1d0021cda113c00b979ebaf26aebd100bd3e6fd4fcc47a300b77c55fb9ca892a00bb293f90369d46100b52a541a194561b00b773b1c9b4cc34900b1070738265339f00afac2ac5034c6b000a750885d66cee1f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨327,99290,0xb3d3c37072b594900b3e01be88ff11530000000000000000000b14377cb0d50c4900b16c75f67d59c390000000000000000000ab21176ffb881a900abfc7460214b9fd00bd24ab6b04bc18400b78b9b48f1090e500bb72551ccc5a42100b5e464958f6c19f00b99d95bea7ec31c00b3e8b2d93e9762900b788cd1216acedc00b187b1f1117e88500b506313a1e3408000ad5c0057202869200ad25778a8cf442b00a3ae15c44818f32⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨381,99430,0xb1398e9d7ce20f7000000000000000000000000000000000000adcec0445f19d0e000000000000000000000000000000000000a7f726e084f33fd00b97fe9b4012400800b5014749f6d1eff00b7e5cbda467bfbd00b33b68a6f8f552000b7102828146ce9600b13fb1a7bf63e8200b503bc76ab2aee500adfca33f297df1400b159adf8f42a01100a9929340aa5425300a979f5daf351a5a009ff525cac2c3d2d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨451,99797,0xb5fe1c270a0012800b15236e0c0f986000b5412e12ea373fb00af9c47b3410a6b800b364a34d2e1a91000ad9c73825dccd8c00b14ce2522af038000ab39303d99562dd00ada24aabc05cbd700a5a847c7afdf03600a5c07023873a088009d0aa21a4eb7473⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨320,101043,0xa9e671df3c3cab100a9f50a329e519f400a9fea01c0e1bd1e00a72fcaf4a70a01700a75c145fd56538300a7755047e4fb2a98a9fac58e68862d2e00a1b18d41c0bd54100a31a720534eda7e00b352edafd8c4da700adba581ae4450a500b1a4621b1c4d22100ad08ec0fb44280e00afc8465ab44127800ab0293f8be47d9b00ad9b5b259747f6200a78553817f9578000a9e84cfe7aba5ce00a342a2bb6b441a200a3100cd499b90b00099963f061ba8f8e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨295,102015,0xa739e46af7c296700a7424cf91c9136b0000000000000000000a3a0b700535e74d00a3d69cd8ab350ae00000000000000000009d6c3f99baaded0009f3e30e74bdea5300afb5dbd3d07596700ab1a6a86e2c80ee00af0d6f1e6117ebe00a9500ac6a0dd22a00ad23e2143a3846000a74826c807f7e3900ab0bd2be6e0ef4a00a3fa6ff6e1c59fe00a75757d0e165f67009fb1260a26e6285009f7ff0ad358b22500970faa5a7178b15⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨352,102150,0xa3a176e94ca758b000000000000000000000000000000000000a12a8e228e7c0060000000000000000000000000000000000009b4325c785556a800ad1ba410164c19800a76b1710b7f5b9300ab5d3971e634e0700a5b0dc8124c52bb00a97c28765d2669c00a3a9c0010f386b200a76022abf1e1ccb00a14880c34aa0c1a00a3c7783b8cfade3009bff0029464a61a009bf91e8faeeb27e0093441e33d1173cf⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102352,0xa974e791632ca4000a3d8eeb9026acc600a7c9e71260823d100a3190963bdf019400a5efc0e9d44a95100a1121b1062fe0b800a3c3c1fd4fa7eae009d9713b2fb8c44000a116b5e8bf8e17e0099134922c3251430099300f6ecb7774f008f45b6e569a7081⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103045,0x9d474814a75f9a8009d5091483211e14009d56c3b4e8aef9000999b526c83146c20099d2d7acd9edf3c0099f23ab84ae01bf00931f99c058d7b8b00952e68a9032c5c400957ddfdd768dee100a5e5057f2d0bab600a132bbdc27422f800a52716200422c5f009f6877ddf5a736100a33ad5d67114704009d5ade496a0035400a117d7ceda25593009b02fa2d6acf820009d4b6314cdf1b2c0095b0467304cbde300955f50842bd48b1008beff7c37ae4788⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103296,0x9995e1306c1e8890099a0cb5601972c8000000000000000000097098a6289aece400972c245458df44000000000000000000008f71f980064c01000917da7ae49ce13500a329330cf1f7178009d76e8d13db317e00a168ad0f392410f009bb7ee1e3d42774009f819f6c0f97bd20099a8451dab646c8009d5d33fd5ef01c0009742c68e5aa93df0099b7a6738ebc66900930862e800036fc00914a65d0f7deecb0085186fcac4a0808⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103157,0x95ea0d5aa83c61b000000000000000000000000000000000000934c12214c8e2c60000000000000000000000000000000000008ba086011434f73009f5ea4d0b7919210099ba0f7cf9745b6009daa2987b36d1a9009903e5263762406009bc83c0f337b6380095f473796948e3300999bf7b51da5f8f00937208ded52b8d80095f3b05e4278501008dd65348310af0c00898fe76163e12db007da52ab0a2c3ab5⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103629,0x9b9aad26bc3b35f0097025c6e007ed670099eee72e525ed0700952c62ac28a2531009903a3f75369d6b00931858f98b521190095be10e56795966008f7559ac9062d380091d3de55512ed1f0087eb66e75bb228700818774fab44822f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105694,0x8f0111d61ecc620008f0e081d607a8e6008f155eef49a0f740089c249df924714f008b20bf3ed33d8d1008b400f54cf85242007f2f99305794fdd0083734156bd499980083fc3d0f2382bdb0097ce138fa1067760093204fbad5bf08900970f0122a5b116f00914429a496735c100950e27a73226589008f1a5f1fe0ef3870091a56979efd1b24008b53d78217ba378008d5b282545d95610085269c6f6cbb8520000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108460,0x89f3b2ad13fec55008b057a7bb8f8a99000000000000000000085acb8ecdd0edaf008713e65347c8ce0000000000000000000079c95dc9f803d35007f7ed3a8ce34aac0093e13db4ae2587b008f2900f60ff87aa0093125711f3fec71008d43883dd16e8ec00910803887344d23008b0d3269f181f4c008d919e4a48e5367008739d5d95ccea2300896664884d7009800812fcb325523ff00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110376,0x85e6fd3ebd159c700000000000000000000000000000000000081c900ea17b4cfb00000000000000000000000000000000000075d79f35294426d008fd97d4ed7ba937008b2208ddab20def008f093bb8297cbfd00893632406815cae008bf5441700ce9d40085f91e279203fd20089796c0750dee9700831c670d01939f100855a64bc6677614007bc9a91ff9057030000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111661,0x8bc21f6c417c11b00871258a043df2180089f1cd93767e012008521256e1ce826f0087cd55ceb77f0e70081c98aecbaff63600854e8d921510eb3007dca6963208d946008114e966c63b648007319e815a14de100000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 11775244250896623950125700964046643875020260671088786460640166661

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
