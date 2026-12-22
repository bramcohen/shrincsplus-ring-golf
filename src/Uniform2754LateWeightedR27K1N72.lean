import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,72,27⟩
def factors := Factors.ofNum 4253 5065 4402

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33e2603b32053600d33e2603b32053600d33e2603b32053600d53e2603b32053600d53e2603b32053600d53e2603b32053600d73e2603b32053600d73e2603b32053600d73e2603b32053600cf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨41,65538,0xd5d722443bea57700d5d7e0a7b0567100000000000000000000d7312657c45301e00d733ba63c949bb00000000000000000000d754dc8d290e4d500d768ac62a5d490600d91255b087fb0e900d50a95306dd1ef900d96e30af87d741700d563fd46d4013ca00d9e85d5d49581b000d5d8625d8d8c94300db44f13d1a8e70400d7355d3b5ee78f100dba918dbdd1fd5900d774cc63d1ee20800dbcae9c4a3180b700d325ba38307a3d00000000000000000000d71e3184f4e46e800d71ea73be2b7e4b0000000000000000000d7727038e8877d900d775a06b056ad4d0000000000000000000d79c2aa747e118e00d7b4aa57b5fc03100d5721b81cf1dea400d544134bf359bb100d5edfc95e59bfb100d5b0aa12a2c6b3d00d749427d740cc2900d71ef76e9c6585a00d7b59417812380f00d777a658bb5dcf700d91c5c98b4f4bb500d7c3a8ab29145f600d91fd78cec7173400d338bc8b28c6f8d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨52,65538,0xd73d844e94338f7000000000000000000000000000000000000d71f4031622895e000000000000000000000000000000000000d529b2fd100e20900db392fbd17ea7de00d71ffcead2e84f500db55119ddb63dfd00d737af641f7e1cc00db65ad5de486cc800d73e7b49147234b00db5d5a2d728038100d723983290f0ead00db18ea5f2b7971100d55500e70fb595300d76a9ef3cdefb2b00cfcb24a85ec9adf000000000000000000000000000000000000d781b5e4bdca058000000000000000000000000000000000000d75c7ae503a1995000000000000000000000000000000000000d56555b3e15d21e00d7ab9296e559fb400d75e1d987ca852000d7d23dea8973bc100d77ad7fa6674dc000d7e9a9f9581451a00d782e74ce0ff7cb00d7df533b789353b00d761d9f7fa0b32d00d780a0c3a96fbbd00d59ae23c8c8fa4000d3d92d8756a3a8f00d10d797e6876f00⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨155,68658,0xd7cda9f45b3562200d767ff1ba2c180f00d7afba1b528a49700d74b034f13e1b6200d779e5bbd3e921b00d713393939765f500d72a1e9f3d0d21a00d58542e8e4d665200d570323686661a500d353252b105062600d14d82772eda4a300cbff3b4a429973c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨353,75406,0xd5155c91ffe247f00d51a3b2c089baf900d51d6de7831ae4000d32665091d27ee900d341eaaa207e98800d351992af60112300cd31a00c3f4825000cf5a3e502c6a8d600cfc33a6babea8ac00db19f360f62744c00d5de4b74a81d19400d9db2876f9bce0e00d58b57d18f6152300d9703139a3fbebd00d51f9bb382042d900d7f6a893ebf917100d35b8ca0ac5cedb00d7010d4031c0da300d101bd693793d0000d112b39b378641b00c76eb6504195d7800d5133d71ddb62ed00d5181c0be66f96700d51b4ec760eecaf00d3238993595cb8a00d33f0f345cb362900d34ebdb53235dc400cd26112242b7e8800cf5476db2e226f200cfbd72f6ada26c700d7871341c69c12200d5db0362e02003100d74ab7a39ef3d0900d5889895c9ca7e200d700f7eca34ebee00d51d7c935fd814700d56042e40207df200d358b12ae891b7c00d36929f1879e8a100cffdb35d70df81b00cd682343d84518e00c7589cab95f0f3d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨525,80231,0xd1ef962a79f857500d1f7dbb4b9016020000000000000000000cfe6869a7930ee900d1083e4f2996bd10000000000000000000c9f601d89cb0f1200cbdfda3e7a146c500d9297c06cabe3ad00d3ed3bd24d55c3f00d7d61ea2d48ad2b00d37d1f29b47cd5700d752483ffd2a58600d1fd933fc38f0d100d5a8dd583560ca000d1160faa0604dd100d3848bbd27a67e600cd4bc985d44e1b300cd01a21b72b4c9d00c3d2fa6a2e673040000000000000000000d1e6ebb03c77d2a00d1ef24ab308b6820000000000000000000cfdaf909c95777200d1025a34b4faab00000000000000000000c9c8f2f82096c1100cbc78b1b924829600d59e62c3d8174f200d3e6107cbcb7e0300d548c322b2d90bf00d3774c2d9e43aa500d3da736f16cf87800d1f4d3a7ac63ab600d32b42150f65e9d00d11018f4755d51a00d112a18519929bb00cd3f168257199af00c9601249674f6df00c379b5959cae1f2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨489,83759,0xcf8cb567a354624000000000000000000000000000000000000cd720e77491eb32000000000000000000000000000000000000c7bb3938d68604300d70beb92a4df30c00d1b520be8dd846f00d594a6fd45c7ac300d141c295a4293e100d513214d745082200cf924167ba33a0b00d3411c89260755b00cd8d7eb92f519c500d105e42b8c0b6b900c9765f56dbbe11900c9487d70d03eba300bff84a25d51a4f7000000000000000000000000000000000000cf80049b4a6af66000000000000000000000000000000000000cd61a710304dbbb000000000000000000000000000000000000c7820f1c1c30d8100d3764c9e669412800d1aa4af26a495a800d31bf3ab614668100d13911e146678a900d1835d62f37407d00cf857ca2ec3a8f100cfc6844e998342c00cd7cb70a0fa04ea00cd74ada7135878500c956a9997f66b4700c5c3efbd32b3d3600bf89f61797f8206⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨405,86862,0xd12c94d1b761a1600cf4bd9ed2da0afb00cfb6fdfde74facb00cdd1f7f588226c100cf1c7620709195300cd0eb269cacf17000cd36c152109bb0c00c9d8558bdab548800c9c479e92a7666000c53c71cbb7c824c00c3110549dfaa5b500bb64bda69955e0c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨273,89918,0xc943760348d00e000c94d0a35e2e35ee00c95354be685d63f00c5afb60b3f2070c00c5f2808952a47ab00c70c478317d30068ebf18a0b67c6b19800c1361a4871ffc3b00c1980f705c8fc2400d127e8f0eb60d3700cbd532fd9bf6e6300cf9bbdc502a42d500cb3b3a4818b44c000cdf40e2ed831d4100c9579dfd443039e00cbf106d2f9cc6be00c7185aa0f709e9100c93507e34f6ca3200c1d402ddf69dd2200c13aac617f0e6b300b914b4cf2fd67bd00c94443a84366dcc00c94dd7dadd7a2d900c954226362f432c00c5b137d745d0fcc00c5f40255595506c00c70d08691b2b4668ebf1d5a64f06377800c137af16149ab1100c199a43dff2aaf800cf77c1cee3a499800cbd6315ff021a5200cf06fcf834717f000cb3be725f75946a00cd40f995b7665fe00c9586ba23ec708a00cb421ddf3cead1600c7191b86fa622f100c798df423493b9400c1d597ab9938bf700bf9cc9b9b400d7800b9174e0fd07eba2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨385,92162,0xc5958f01851efa400c5a0b15ff35950e0000000000000000000c31b8948ab4908400c3431e6a77779e10000000000000000000bbee43d95a3c24100bdbf4d65312be9b00cd8309d186b89ed00c92fcac888b72c300cd06f0c202012c800c78e67fd0e244f800cb387642157f38c00c5a870613f924e800c9363172507638600c35d75db18829b300c5a21fe3ceb003800bf3424321133f7600bdcc91923af8b8600b58647b72fbaf330000000000000000000c5a0994412b6d4900c5abc063ea3878a0000000000000000000c3257aa6f0a4b2f00c34d1f3fb79e7650000000000000000000bd0aa83e5e09a8400bdd56e82996e70300cfb0d1d2d77025400c937243d30d05fe00cf260aec74cde0200c798178c57785dc00cd5d6bff169a2d200c5b382a2a075b2c00cb5ae27b9e0ab4000c367808092a768800c7d3953978fac5800bf3f5ae85416eaa00c1018615278139f00b57bc361adec755⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨789,92950,0xc3037fd59bcffa0000000000000000000000000000000000000bf89958df71397d000000000000000000000000000000000000b9b470f3046f63f00c9e75ab4120926f00c57d2fa8edc62fc00c948ec74a867abf00c3f139ee7ce4e6300c7860b3af517bc100c308e7d6949ee2900c585ef69e34fc6a00bfb46d465df841500c30be446befc22900bb626ffa4cc4b4000bb2c7334db6385700b1a75f3bb5f5a0b000000000000000000000000000000000000c3124c55dd5c329000000000000000000000000000000000000bfa72871e9da4dc000000000000000000000000000000000000b9fec1bfd50568600cd1080335765a6000c58f8eb32f9591b00cb6fd4acd4f32f400c5051a8e8c272c300c9b42e3f066572c00c317cb8c23689be00c7b40f23a1bb0e800bfd28cc26f3deaf00c52b945f3d4365800bb8ae7a823b88ca00bd4ffd3573f6e3100b314f66544c1234⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨867,93145,0xc954369a484e60a00c300455b4a1522a00c7ca330a6da467c00c14f3428da3bc6d00c70e8f35b29f71500bf67108549306b100c50b1d8f582577e00bd257e45a89fbde00c160393ee5dd23000b7c5e47fa137a0c00b977cdf052d7e3f00af3f05644273855⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨535,98045,0xbbe1007ea493d9d00bbef39bfa498ceb00bbf8913853664fd00b93daf2de5a04cd00b96a6db6c20c79100b983ec59f89902900b1f0725a9ebec4d00b3e9cd9b23451ed00b53dd8e2240b8e900c52824975bbadd900bf983dd5975040800c37aec940a0e8cf00bdf8c52cc251f4700c1a97ed00b36cd400bbfeee837394e8300bf8fc68efb587ec00b99419ebee49cc200bbf9b4cc485040c00b56a7d93720ed7400b52cd843a9f50a700abe4cbc7d2a0181⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨332,98954,0xb93d51c3c7ce2e500b9459813215d2730000000000000000000b5bbdb25cea9a5800b5f32c38d8d41910000000000000000000af975928c296b8100b1636ac675bd9a000c187b979788377d00bd09831b5fef6e700bff18c400be690c00bb467176f76aa7800bf173772d0f1afd00b94b59c17d6f28100bd0afcfab27488300b70bf50fef4964800b9687234871e04e00b1e3e2d6354214e00b1a33986a5f08a500a934fb5e61404fb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨386,99090,0xb5ad86c17912fbb000000000000000000000000000000000000b34051e78131169000000000000000000000000000000000000ad64c07ae2e74bc00bf036d406db59aa00b95cabb3e115c5a00bd498a0cb7f20d100b7ad420242017bb00bb731f58f7010c100b5b5d0113bc1ce600b96498f0d03103700b35f77a8e53150e00b5dfa9071ffa0cc00af1b2d59f2af03200af0ef2cc490b38f00a56c3b3fe5055fd⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨453,99455,0xbb5c31858d2d57300b5cef19c49002bc00b9b82947ea3d76f00b51b5c2e5619f3900b7eb4545019692700b31d47575c14b2400b5cdc03774a0c0400afb58fc8c8f3a2f00b3256de49381dd200ab2eab31cc19da300ab452a218c041e200a1887a8d4d52519⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨325,100693,0xaf543993c4f772400af5e51de559f3cf00af64f3283698c8500abadf097f45d22b00abebd05253e685b00ad0788ca900b4568ea535bec214ec7a900a73820ed808f5f000a795d26636efdbc00b7d36e864d0fb5100b331d3f611ae64e00b72306f52489d4200b16feb66333db1500b53d8f939cd712100af697782288de1900b3206a57142849800ad12b85840b380b00af5ac1e11829f8700a7cf29b51d1ae1000a78c04aa3e71140009f2ce6d830a7628⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨298,101660,0xabbba1b891b6e2500abc759b9641877f0000000000000000000a929e793f4af5a500a94fc6b024a79ec0000000000000000000a30a8d6a081589300a3ce0a3982de4bb00b53120d8722fd1b00af8a994e38a76e700b379000d122a5b500add79282fa5bda800b19a9447a3f319f00abcf80e2e7a0f1a00af7b68858174d4900a968f11beac727600abebc56dc371d1900a5394ba2438a0e700a51aa762632d14f009b958ef48c12541⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨355,101800,0xa929e54166140ce000000000000000000000000000000000000a5ae792f18af2ed0000000000000000000000000000000000009fdc76f648127fb00b18f81e5dca1ddb00ad005286e14c23a00afedc7dbdcfaeac00ab32df78a44689b00af0e21ce307ddb800a92fb7c24b1f92d00abf7c3444fbc68600a5d8d18ddb7e76900a9490e49ac037f000a175a35bec5719000a1789ddf3f8cfd80097e912957bf066e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102016,0xaf095b1bbba6fba00a9514d61deaf33100ad470bbfca19b0f00a79281e59a3e9de00ab63d1da0cfe04800a58af64fa4b373600a9465e7eec0a9aa00a3280481e6f52f000a596f56139f310e009d98797519a0f2b009dca71c1dfe5a710093f32e6e79d5fe6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102711,0xa1dcb0a8bae123700a1ea11ff178d49e00a1f2ffe4f752026009f2eda81a5e7f99009f573a13c7ada2e009f6e0cfd31b9a750097b2cbfb8a441220099c4beb43e326be009b1d542e3428aab00ab5c9e0456e785c00a5b9f05cecce68000a9a9c395eb9ce0f00a504be0dc9e634e00a7c88aa8a141bcd00a1f8e9b0077206200a598a38e02a45c2009f7c64f99a532f400a1e9cf7d5881730009b42b8bcd0acc73009b0c4997acb034600917e2da0f7152c2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,102959,0x9f2a41361a2875b009f322ce2f3f271600000000000000000009b8a7d8836eb176009bbd195742c1d2e0000000000000000000951a4a8c8a6536900971fa1421e0c8e300a7af2648e9fc0d100a3108face8e6c1b00a7069626464ab3200a1412453abc8f2800a51a259de450e87009f37995c0926e3500a301354805a6755009bde3236e414674009f4730ea49d094900978d2476a2c7f110095fe04c6b8d0ca60089bfd26468d64cd⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102827,0x9b6a9da4440eca200000000000000000000000000000000000097eff4043434b1d000000000000000000000000000000000000913f57245fd75f100a5005a22f415486009f43e996356440e00a338add21dbc14c009d7e5d9a84eb7eb00a1504edcb6f1798009b72379584bcc06009f31809be340fc8009913e2e06877034009b75c71a19b5f1b00936378dda3d5306008f3e75629a12ee0008357e86583b24ff⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103323,0xa12e6ca361909b4009b7d553289908e8009f6da0211fbccc50099bcebdc08d0d24009d813748589458f0097a15041133a411009b4ca43fa32ba9a009517f24375c643400975faa7c6736eb6008d791c3903ee31500873f474cca17a3d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105416,0x9380e5d3f9637e60093943146cb2153100939f1e02207fb72008f53fd312268461008fb35edd9a14302008fe25424eb24ade0083d1f9213c05e6600891ce857dbe8f9000898607e8cfe6931009d56640ae458b8f0097ac215cc630a58009b92c63fa2d63800095e2e39d114bbf0009993051e9a7b24f0093a68fa5049c56200973bef7827eb12f008ffffe9be0694e1009306e71789249430089c42ddad419e440000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108200,0x8f77e5c99be182f008f89445f26d5a7200000000000000000008b45a94a9ee4a07008ba224d89a1d98700000000000000000007f5efda1426cf59008525c9adb1a52200099667b56334a93b0093bb569e2e97fac009799ccb6bf8def20091e45abefba253a00958bc5eb796af06008f94cbd51c370c100932e82eb8cd0507008bdb287eb906b61008f1065f713e92b90085d245e22a719150000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110122,0x8b6ff9f32c12b1d000000000000000000000000000000000000875c63a7b98f18d0000000000000000000000000000000000007b69ee418c0207d0095626a5821d1208008fb304dd37dac1900938e1564cb9257e008dd2978d594f5050091797a014678c3e008b7d9025b832eff008f1d8e4f7716f620087b095adf6db054008b07f674d76148800815f3771aae6a690000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111411,0x91527a7a87c0b7c008b9d5fea77643ba008f7741abc6cdd650089b4dead9bf6b48008d5ce6e2118f2fb00875b134c473336f0089fc2840fe5c2ec00835e0dbd2f554cd0085a6b0a242120df0077b0ae0936d12d40000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 76212704509166661597475943192966500862992743884239748502387517989

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
