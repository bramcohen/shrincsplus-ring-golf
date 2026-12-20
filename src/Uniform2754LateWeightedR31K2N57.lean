import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,57,31⟩
def factors := Factors.ofNum 4288 5284 4467

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34be791d5b5a9900d34be791d5b5a9900d34be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨60,65538,0xd5ce0efd85b79c600d5cecd60fa23b600000000000000000000d72ac0a6cf0468100d72d54b2d3fb2130000000000000000000d74aeb6b8115c2a00d75ebb40fddc05b00d90d31cdd757b9700d5059a78970918700d9674d6b6f10d8500d55d4f74c4db32e00d9df030f2a6747500d5cf4f16d759d9200db3e5c55607030400d72ef78a6998f5400db9ee9231497db400d76adb4229f595d00dbb7980898f240500d1b37c73a75229c0000000000000000000d725df0739d031a00d72659d520486ba0000000000000000000d77bbed7cfcf39500d77f1254513681b0000000000000000000d7a3382e12b74bf00d7bcc70b3aee0fe00d57adff93c8a11600d54cf74458064c300d5f9a6f94eca11700d5bc7dc9889c6b500d750ea43643d9a600d726ad7f8e97f7100d7bf3c69c9dbf3100d7812ea6edf95c900d9217d39bd2116a00d7cc6b54be120a200d91eb18abaefaa400d1de69ed6a3fc0c⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨78,65538,0xd72d37cac513fe9000000000000000000000000000000000000d70c55a7e02cbbe000000000000000000000000000000000000d3fec62fe19d2f400db2c12f2035081f00d713ccc36de34c200db45ea357c752e100d7299583be6706400db540e26e940f5b00d72e2a31fa7ccca00db4896e698ae36a00d71098d4e9a7f0c00d9fff86dc2d7d5900d529c11e1629a0100d5fd5a4740f028a00cf1cb8220fde6d9000000000000000000000000000000000000d77f1b0224d1533000000000000000000000000000000000000d754deb25900ba6000000000000000000000000000000000000d54127c34acc43c00d7ab6e4fd6592e500d75f0beaa1e1cd600d7d0e01f238d5d800d77aafba0c7dc8700d7e5d01de841beb00d78053b7c977c7100d7d6964a5998fdd00d75a5e5b327beb600d76e00ea18751c500d577cf8eb87cf3500d35a2823d6c659100cf5da84abedc183⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨194,69101,0xd7be891115c8aac00d75beb33e9ce03800d79de4c06ac182500d73c9d0594a431800d764f795a1ab4a700d7024fa5224285d00d7121c9fe517b5c00d55f584b406d3ba00d53e27afe209d1f00d30faf5d839100600cfa23e6b98e02ac00cb0fc335bfcaca9⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨330,76373,0xd3e184d09951e0a00d3eaa8cfbf82fcb00d3f0a9a786ff28300d1de4334155af7f00d307f8f15a651c000d3162068978ee8f00cb7a0076890985d00cdf2e93609b393200cf4d8eb921b4aa000db02c3166138f2000d5b4ead083147d800d9ad3ae8db177ae00d562ba9e88c766400d944bb7b1a2a52a00d3f4c0b1f6aa12600d7aab365eb0f27a00d31f1bbae2225e900d595877f85f63ac00cf81075597a7a8700cf301dea4f0e7cc00c59b3cc3d5b4a7000d3dec2ce64097ea00d3e7e6cd8a3a9ac00d3ede7a551b6c6200d1dab0e0f16747f00d3062fc7c86b44100d314573f059510f00cb6cb427920b03100cdec430e8e3451c00cf4a3ba563f509400d776c31fd0fd43700d5b2b4e9c1aefcd00d7380eb7f52ae7600d560e745407c13400d5d9acf10386bfe00d3f1feafc161b0500d538c30c0026dcf00d31d5291502886b00d32aa826340137100cf7db441d9e807d00cba38b49ce664e400c588079686b5dc9⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨465,81541,0xd18f170bf1cfb6400d19666add54a9c10000000000000000000cf6fd3f38d81a8000cf9391f44a957ab0000000000000000000c92c7ef029c424200cb44fa379cec9b300d7fe9486514718900d3a4a8bb947db2900d78bc7adde2aa2b00d33e2eda42dd4c000d7153d6b9e6f86300d19b75676e6599c00d54f46ed620bcc600cfab29475fff81700d3207d7e51a7c4800cbd2e471749293f00cb23b67cc5745db00c1f339a76eb45170000000000000000000d189e32d378950200d1912aa553a173d0000000000000000000cf693d1c3689daa00cf8cd676506ece20000000000000000000c91546e0cc8325a00cb38580a7fdfbdf00d573691e27e001600d3a020ddcecedaa00d5212cda1806fc500d33a92ee74835fe00d39662f312db77c00d19633cf2c236ea00d1ede84857447a700cfa456878337d2c00cfab07dbc476efb00cbc5a1d4cfb67eb00c7a2164514c752f00c1a5b69b11d19e7⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨472,85119,0xcf2b382c270acf5000000000000000000000000000000000000cd07fd9eaaada40000000000000000000000000000000000000c5ffef5d15443d800d5ad56c9d9fd4e400d15bfe0ae96cc7900d53e29097a23ccc00cff5bd2dc4031c200d3a5b121dcf315d00cf2fd0bbaeb0b3f00d1db449a9437f3f00cd1e2d7378cbac800cf6dc41efc342cf00c7e16f0cc33faed00c760b836fc2f2c500bdf5289025a5780000000000000000000000000000000000000cf242c581285a6a000000000000000000000000000000000000cbfea940e69e4db000000000000000000000000000000000000c5c8c32364727c000d3393ceb1965a1100d155a05e3225e8d00d1d2826f0b8aba200cfebc12e4a1e35900d1363790c5e332400cf28b8caa60353900cf5fa769255e9e100cd154c64c90efb000cd106d7ced4118c00c7c280e8cf9947c00c5004c4f1aa0f7300bd9a0d4362424c3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨459,88159,0xcfd79e1e416c3ce00cdf4d95fc798e4000cf524d052df17c800cd590fa44fbd7e200cdab80d0001210b00cb851bb5aab5b0200cbc23c6b1fdc10b00c9429a8445269d000c931e6bbc0b8db300c36b3af5c7f349200c11a0bf8cd6549c00b9430e917ab05b1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨315,91265,0xc7b211dbcf1240800c7bfd6b96f307a200c7c8e1c15e0940400c50bedfeb282b7b00c5398c3dd98c92500c5538a58e4c55a670bd1442d336f619100bf5046cd2e1291400bfc0b792cc5f99100cfa77c93d73132c00cb4db29a0628eb800cf217d85fb6324d00c9b78057f9d4cbb00cd56827cb4978ec00c7cf0af86f51da400cb46af692c1ebf300c56408cdd7d137800c7728fde09a86bd00c102c40bf56684800bf23f42cddce53600b5ced14d896731400c7b3234e11cfce100c7c0e82bb1ee07c00c7c9f333a0c6cde00c50ce343575500900c53a81827e5edb300c5547f9d8997a3470bd19a603d5f553f00bf520874a8152e100bfc2793a466235d00cf139a0e36537bc00cb4e62968bbc33900cd7b307fc00f1e900c9b86bde2f0613900cbc30ac0f4e0b7200c7d01c6ab20f67d00c9b2dd421ec90a100c564fe127ca380600c5fa27039b45f0f00c103a4dfb267d2f00bd89ed357063f1d00b5d38a7105ec809⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨380,93697,0xc3fb3cf03531c1700c50543a8f19cf840000000000000000000c1455982907270700c17942abc5549ea0000000000000000000b9db707d4d0e2d000bbc77d2c891c13f00cd046382c6cc75c00c795f524ed61c6e00cb5ada5d082b2b800c70435d0944153500c99012b6ea84a5e00c50a9698d5e1dee00c77ba29c8c25a3100c19bdf7cb642bfb00c3d73e3f46726dc00bd42df3f4490c0b00bb9d361b7b6cfb700b339681730e01d20000000000000000000c5039afd7ab778e00c50b4357b7c30e20000000000000000000c14fb7911cd89b200c183b4641d6c6780000000000000000000b9fb670def9389d00bbdcc5e7fabd24500cf2a26711de0dc700c79e3f91d4e852d00cd8d2747c5fa6e700c709976b9e0437a00cbca176db14722900c510986f0c1c6e700c9b2b0917ff898600c1a65daf528272c00c70dca9319c4e3000bd4dadfec32eb1800bdd9229437b329700b338e7309ddf68a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94685,0xc12e85f0cf66f7a000000000000000000000000000000000000bda80eb1edca92b000000000000000000000000000000000000b78b0303bd9aad500c932a6bd268705800c3dbfe33e10992d00c794f6d344780c500c32ecbc37fb425b00c5d11ac2c362e5200c1358e545ce40c100c3bc42ebed44f7000bddde0d7463891700c11b2f38bdd3d7500b956c396cf65dbc00b7e863506dfb40d00af3f01789c15ec8000000000000000000000000000000000000c13d4bea230a84c000000000000000000000000000000000000bdc410fc097f299000000000000000000000000000000000000b7c888f65d799ea00cb5f1f2b54bd5a300c3ef5998103f5d600c9cfb11ea7c5f5100c33bb1007509e8000c90a46e220fc4e700c1446db43f9070c00c5fcb020640d97500bdfa7844ad630f700c3444071d85b2ff00b97a05f95f2e79d00bb179b5bbbf728600af9e269762a5518⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨923,94980,0xc7987f8eeb7cd9500c126b1af6c3ca0500c70ce0e46631aa800bf776939bb6d11b00c5334cb300fb65400bd80fb8351ea97300c3219946142411000bb24a6bc55ec1b700bf61364f3b9890b00b5814280093b63e00b722cc27f3ffdb000aba62caa1fc14d7⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨523,100657,0xb9e284d10b931f600b9f226158a1a33300b9fc6a0091b4a6100b72217cbf098a5700b74f723bff0ae9d00b76949b4106150970af7cc8f88cb5da300b184cbdd026ad9400b300d2c1b9ff88100c34a5730a2d722700bdc0b4b23df6b5e00c19a1f97289378800bd0c382ea1e52bd00bfb9a582b8b47e100bb01b4314eb1d1a00bd8744cfffbeea900b779afa48dfb8a800b9beb05a9e9b39a00b32707279a533fc00b1b1466cc48d47c00a9307b27dbce5fa⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨309,101558,0xb724e425efd70d200b72d739e62df7af0000000000000000000b3757bfbc3ec8a300b3aafec83ad97680000000000000000000ad1fccbee64499400af085094da7ff8e00bf9105b44a1b7cd00bb0bf0cfa41461000bdee73e85c2f49300b93eb170efcc96800bd0a5b7c3aeb6c100b7336a2880f65a500b9e1f86c97cd9c800b3ce9d0dfc807a900b72a30d16a9e07400af7364b29f4c1d100af11f10de0551b400a56ccb6b60f8a1a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨364,101614,0xb36ec9295afbb04000000000000000000000000000000000000aff8844e5b3b40d000000000000000000000000000000000000a9d749108759a2100bbe78523458290200b7433d2eed6d5a600bb2cec14931038f00b5818b1ba35c85700b9460bc64e9298700b376cd02c61357800b729c341376807a00b118f7b7c72d4ce00b372a4d306b84dd00ab8ea1633b53d3100ab41c0583758e1700a188d2c0fa49744⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨448,101836,0xb92ce7370b3cecb00b38b2cdda3b7f8700b7724a8c95ac3e300b1d58ca9590b7c200b58e6bcd7632ccb00afc37160bee0e9500b3644a32db004a800ad41d5ca709767c00afa12461a52846c00a77a9b6b4a2a99b00a75e95b337f9810009d7587e15471cc0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨310,103032,0xabed30182cf459400abfd29a39e485aa00ad03d3c47ed73a400a91d1cb4603239000a94a9f220d6f84400a9648d63606753570a14be0cf18b8fbc00a3678e977002a4b00a3dcc1ec1972a2800b5744eb011559cd00afe161b08300db500b3c3721c895b8ee00af190d9d92b239800b1da7f95868dafd00ad0766b5834140300af9885c57d74dd000a97501c97149c3d00abbd6e0122e6c5a00a5123e1aed335c100a38eb9c7ead3761009b0877d8b3ccd67⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,104035,0xa92817ea29f5e6a00a930d7cdcaef92e0000000000000000000a56ab181f3bbc6500a59fe8c225266aa00000000000000000009f0f3edab6d0138009fecdd1043542f200b1bfc86bdc095d000ad1e2d38dc0aea600b10d4f019bf728b00ab4bd9baa073fb700af1a686c4d92ef400a936f011e64091300abef28bb74b4c5800a5c3588e73f944e00a9261a4bb8ca5d900a15a705d53a16de00a108b68e9f9168700974faa4c034577e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨338,104191,0xa56f07a9da14028000000000000000000000000000000000000a1e7b61ad307b710000000000000000000000000000000000009bbffed9ce9bb5400af0d90721b1800000a956123759c0f3d00ad4459c5c443aae00a78d6878f1306d100ab55d97a049d8bc00a5772ba97e9a50500a92ef00defdf42300a3102f3ab51469900a56cdc6690d0d1a009d76964a7280404009d3c02951631d4000937198209a774f5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨420,104381,0xab493a83c42aab400a59e16aaa6394c000a98b28ef131779100a3dfb119bd27e1b00a79e40eb05e15bb00a1c0ec7605fd40f00a568b6a5d8d77b1009f3754b44522f1d00a19be22d703ffde00996a2b11fa958d200995aa112bc589d9008f67798d0d17156⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨288,105455,0x9de9e8efba3642a009df9cba8fa25869009f021d48aea9f94009b16280a4badc13009b422e370fd60b2009b5b43ce958239570934431fc2b706d800955b968c1b2952a0095cbb3275fe6ae000a7940c4344f617300a1f4f84541d4d2900a5deb68089dfc8f00a11dc18894ed8b700a3eb9b23d6dc56d009f05ab1ea4b2fd000a19e0bd00387005009b6b2eb80a7da9a009dbc3b7267897ec0097082814f959715009590b76acc77916008d00af535625f4e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,106278,0x9b273cb61ee03d0009b2fee8b7bed40c000000000000000000097647e4180cae1b00979829179b0e7c00000000000000000000910b8d86450663c0091e0cae15e4a3cb00a3e42a57c14d643009f291d28bffafe400a31d22fff700e5a009d516b55a91039b00a124fc887438f45009b35fd0b3230af4009df83b508cec1fa0097ba8f67771b023009b2733e041e2707009350678e70ab27200930bdf09d5ecab000894888fb67c1c5e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨313,106264,0x977002204a6046d00000000000000000000000000000000000093e2962ed25a4670000000000000000000000000000000000008dbcba4e1e1e44e00a1239b5543827f8009b63b7d9d3f61eb009f582a61297936d009995771ba02afd2009d641f8eaa79c6f0097781d1671e3419009b365608631725b00950ce8976902cc7009770de251131321008f6fe0ec2433c02008f43a774b7d5d7900856ee61d15ae0b9⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106332,0x9d6525da13562750097b04882385c592009ba4fa76fd64de30095ebee114aa8d590099b1d86810f30540093c503ae4f58cb0009774058c47a70c90091364292e625e300093a421f953949f5008b6943283b8c4ab008b65bfe21cb593e00814dc8b38c9cb36⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107009,0x8ff7168ba14ed4700910337ac239e448009108569d30aadf9008d20fb31640e666008d4b4c0b5c5070d008d63381443def8c00854a454e72edb4700877547b9ea11f950087dd907a5fd5c7c0099b21192dcd64130095060523e112d790097fb11d1881ed30009326cd1f6fadf2f00970157d3dff6c0900910bbac2b79b1d80093ad8db554cf70b008d7240bcbe095f2008fcd7ea81270f0900890fda62946a4c700877c0a89c613050007de98c8f3819e41⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107270,0x8d323df6944e829008d3ad6ae4c9794000000000000000000008977c2d2c6b36a80089aaa2a86bff4d4000000000000000000083117dd19d0c1700085066cd932654b800970134a2b2e9b33009136330e876965100952c64f034e5437008f5d81d4547431a0093330fcdc5bb22a008d40bc76687982c009107a6c6fb7e2050089cbf6327d2a817008d36e6c2e15904f008564d2b20cef3bf0085037b5324c53b2007b40349e4ab6789⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106678,0x8973f63858f3a6f00000000000000000000000000000000000085e73927b6dc6ca0000000000000000000000000000000000007f7b4edd8ec7c7000932b8ea0aa5dd0a008d698831d1f4dab00915fca043cd71aa008b9a31d3811d2f0008f6ade0babc0aae00897bf4041277c10008d3b6d95ff0d28300870f2b5a3ac65460089752aa5aad283b0081687aeabf8fe6a007fb46bbb08d5d6100731bf71ce622486⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106516,0x8f555078824678800899bb41f47ecbc6008d9089c4ba6855b0087d2350ffc2593c008b9a02c15fc49d20085a917aa2ec08fe00895aa25c7e709ae00831a3683daf16e3008572d3c65e86616007bd55379a56b4fb0077a49608775e990006b65414d3f64bd5⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107782,0x81907d6a3f20a4a0081a424f000b704d0081af45cd46f682c007d727e0d2a9c559007dd2a56cbc641ab007f00fe046c6a72f00732eab8c3a8084b007765c127a8b69c40077e8957b714c8fd008b7d532209f6ab20085c9aac8b6121060089b78038c3773f70083fa6c88a87d4e80087b140a71a15ed30081b6daf5d25912f00855417d5af7e59e007f0ff1fe848908500812fab34c49426f00791af6f7352f984006f5a44ea67a5ed700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109754,0x7d9740cb08fade7007da92a81beb3aea0000000000000000000797a6bbbdf4028d0079d9f9059b9e13d00000000000000000006dc7f7c949f6ac8007370e7c02278db40087933eec68f33ef0081e04901b6021cd0085c7b1a6fec81de008104018f07cd4fb0083b6e091c03962a007db50f4ea08c18700815496774803859007b0a751106d3966007d46ecd746d212a0075240ba116ba1bc0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111039,0x79a0b2a696fc14900000000000000000000000000000000000075a3e1116cbc2f600000000000000000000000000000000000069d62e0be7dc52d00839a28ad322772d007de61a471619db20081ca3d11a32ba83007d0413a83c634f1007fb44b6db86eda80079af0ee28d9994c007d504b81c36a2880075fd15c0eae55350079454be195d2ef3006fb9048dbc7a2580000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112031,0x7f970c1b462c3400079e094b5956bea2007dc1e5e992598ed0077fbc194ff1e978007ba471c2e5f2b6a007598e8a222f742e007936e1823ead3520071ad4cd26ab30b7007508d4d1c7200770067190b6c32cc0120000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 21107458698715012462843911680308093385518643148071567258816676

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
