import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,30,26⟩
def factors := Factors.ofNum 5432 10352 6137

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d5451ee98c8b94100d5451ee98c8b9410000000000000000000d7451ee98c8b94100d7451ee98c8b9410000000000000000000d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨649,65538,0xd5bf80dfce7ff3b000000000000000000000000000000000000d722bd52f1b46e8000000000000000000000000000000000000d74eef28fda49cd00d90461adb8c656400d3fa3604a99065400d95b8ae3af65a3c00d551f5e8314645b00d9cf2c11670386800d5c00295abb616e00db336abeab18e5400d724602a875242a00db8eac57656efe800d75b0f2a29be2d000db9b1a8c21c714100cfa6bff08d1a7e8000000000000000000000000000000000000d918b561466b9d8000000000000000000000000000000000000d96c940dee6f7c6000000000000000000000000000000000000d9a359e94b4889000d766fadbfcb6a5400d73db79223bcaef00d7df1afc454817000d7a81fd0f19b23200d93f1c61e6729ef00d9190755eef092300d9a7022998eb57800d96ea5555c006df00db10615329fe45e00d9b2ac5ac682d6a00db05323997bb06a00d1c03dfab7422a2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨927,65538,0xd982139f234553d00d93f84949da4e2e00d9a22f79f604dc900d9570cb4f91afa400d9b1a3f77097d5400d958bf52328d67900d99d2b373c9060500d92f70b529212f300d9311e8200cf3d600d722f20e18bca7a00d31cbd8901839e500cdadda24e663aca⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69813,0xd79ac00ee8b181700d7a0d98feb9d48d00d7a4db1d029ca6c00d5ca1f77a57750f00d5f508008e914cf00d706bd6b8d4632900cf26ee36a7e5ee600d1df58816990e5800d349bcb34843a7800dd574a963503f1000d92b6388387c7e800dd388dbe9330f7c00d90bdd05c0fd63200dd061c9d91d2b1500d7a795d07f10b0d00db7e9ce74c7190500d70e7f3cbb0d4a200d99049c5ab8a16c00d380db70289947800d1c2ad6a9e339fe00c90574117a0f44c00d79bdbfd60f866800d7a1f57e63e42de00d7a5f70b7ae38bd00d5cbc05cc1383f700d5f6a8e5aa523b800d7078dde1b26a9d3acf2f2d1dd7d992f00d1e2c3120dd5be700d34b71fb9a6614000dbe40d3f9ee570400d92c168bb1b2c2a00dbba3373dbcc96000d90c834f4e5888f00db74151b97dcfe400d7a8b1bef75795f00db10f0b9bcb735100d70f4faf48edc1500d91ed94c6de569a00d38290b87abbb4100d12dd31eadca9a500c90d96a1bf73b6c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨638,77701,0xd56b0f74f92086300d570f91f316136f0000000000000000000d35bf21ea10737100d37c9f0ce1ddf3d0000000000000000000cb9cd1eaa6f743b00cf19dc75a10a55200db9b0f5f6b4a8eb00d758fff9c37faf600db4e274f8e1b0e700d711ee91d0bd75c00d9eb9c2a33aae0500d5750d7278f629f00d93635a5aa063b000d392246b4f2c87800d710ded22415e6200cfaca8b705a9ff300cd68c858279324700c516d30e98fe2620000000000000000000d56d2e82a8e028500d5731b75506424f0000000000000000000d35e7f8b2d07a1a00d37f3d2f87ddd670000000000000000000cbaac9f3baaab4900cf1da8056d51c2a00db23ef4ef6f213300d75abc19a9bfc0200d9dcb1260773ba900d7135ffa52603e400d95fdeb2e916fea00d57732052d1663600d7be6ff805c9cb400d394cd28b0033ef00d58ab98162ea13400cfb0c6b55402a7d00cd04b17b1d9ab3300c513104cfff35a6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨675,83230,0xd30f491232fc065000000000000000000000000000000000000cfdb41608b0d97b000000000000000000000000000000000000c94663aac17c5d700d97471adc30ced700d5308e56988feb500d9198c3d4fccde100d3bfc438e62062d00d77b8fdda62fe1c00d31351df9954ecc00d5aead18beeedd200d102353b185eb4800d3433a23be8354100cb80392b8447fe300c98864ae0b8e43100bfe065500b243f5000000000000000000000000000000000000d311d1270c32870000000000000000000000000000000000000cfe090c13517ee1000000000000000000000000000000000000c9504571f5434c900d909c7505a5e96600d533059b479d9d700d793d565c8fc6f500d3c3929c408ca9a00d7113e6ffacafe200d315dee2826f89600d53802fc342038300d104f38a1c8896900d1d7f1f673d182c00cb862a16bc0ce9800c91fa63a036b3db00bfe6beeac9114a8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨750,87531,0xd5947574e7d374d00d1c9fd370f0c5ea00d522ef5f0519e2b00d13d1095d26bb8c00d36e38bce4fb9d700cf64b3da22b387000d17a24891ec3cac00cd2022df978921200cddd1e774a8ddb200c700e31c29c81b100c50905d83ffec3500bb46576dfffb046⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨631,91513,0xcb767620d6ab70b00cb83156fb1aa12500cb8b5faac030b0600c7a77f0ec4b836400c7f8fc1d75fee4400c913b53b016faba3abf350e81f6b063800c1b598811e1a67700c32a51b045c639800d37a3c22b7eb5d100cf29d5b49d9a36800d3012141e1c41c100cd8545c841df66400d12bebe5cdbb5d400cb9105874f1ca9600cf1472cf12d688600c922708e10059fa00cb18254dd844b4400c35afc9beb2bd1500c127c528669b5cc00b79ee0af7dfb1e500cb79a1853dbff5300cb8640d418be96d00cb8e8b0f274534e00c7ad09df11574e300c7fe86edc29dfc200c9167aa327bf3793abf4ef01d4c5105400c1be1dc03bdb44000c32e944fd4a6a7b00d37b3b7abc83cf800cf2bd82d3a5e19600d3038924c91e8cc00cd87ff38d69ed6e00d130849baf5757200cb9430ebb6312de00cf1c2a31e55133a00c92535f636552b900cb2a0b5280d8fd900c35f3f3b7a0c3f800c135b224ada9fc200b7a9db6eec1cf19⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨662,94778,0xc7937a039c3809a00c7a0f386cc4e4900000000000000000000c3cd1b70e13034a00c512b582b422c6f0000000000000000000bbc60393bc825dc00bf0e4f9b3c954d200cfbbae82acb788900cb5858a45e460c300cf22f1d3930be2000c9b1224ca9f9b3b00cd464c99c1954e700c7aa57c5ad9978e00cb26566aa819aec00c53038c125cb20800c746fe6c1f91de700bf91473d0d728f100bd5ed67f506dcc500b3e36e2238c7c150000000000000000000c79a9e9a6e0ab1a00c7a82ae10b4d1c20000000000000000000c3d8bfb8633299800c518c08611ebef20000000000000000000bbf6e9ecd267fb000bf1907545cef88700cfbdf5a8dcbdd2700cb5d4cd764abebe00cf2679c1704396200c9b7b23396692a100cd4c06d8ca4272700c7b19be8776ab6400cb2e7fc08bd7aa900c53667db859e09800c756ddf3789689200bf9ccc8dcc7604f00bd6e06477ef7e2900b3f8d4ef4bfb4a8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨693,96479,0xc3b7ed80689a4be000000000000000000000000000000000000c113004ccc1d3fe000000000000000000000000000000000000b9645f9b82f032500cbe791c47af467a00c7779728471025900cb3a845f8c74c8e00c5d0e3b8d16e3e200c95bf23be9b302600c3c3a31e331805c00c7396039475e23b00c13e6e781627e4b00c3670276d75796700bb78815fc4df36400b9842e83d5adb1f00afc75cecab89b78000000000000000000000000000000000000c3cc9edc3330f64000000000000000000000000000000000000c124a17025f92f9000000000000000000000000000000000000b9ab0b9864220f400cfadf4cb036d06300c78625c4e8f06f000cf155a3b421bfc200c5e3d37a8f81aa300cd32d4dc55559b500c3d878bd444e64f00cb14589a82af44100c150843f6c7c85800c73c966c4c657cf00bb9c71f647ed08800bd565004c1adeba00b11084167f479ed⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1653,97251,0xcbcba524d43de9700c3ab236d9bdd86900cb26189a35ef8e700c30748519611fb700c941e1c04b3205800bffda8daa0b46db00c71c187ac4c239000bd5c9150453fe3c00c3337607099f1eb00b75baf532186c8a00b93d7c9ac7e53e600abfc583eb049f52⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨973,119803,0xbdf7dd13037829100bf0672a411d007200bf0d5abcd66524e00b9bcabbe179219800bb09add689aba6400bb22602b242fc313ab13a46fe29e472400b38c9d1a9076b0c00b50dac752b6a35f00c937b3f3e387b1800c36bbd906009e7d00c7439628a7eec6800c16860998e33a0100c51b5726289acc400bf120f5482c146d00c18c8eeed39d57900bb320c17bd9699300bd4742744c02b7c00b53959cac73e6d700b33fdbfae8a59f100a92f7c9cf97eb08⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨291,116763,0xb9f657389103aa200bb05020ca021b900000000000000000000b5dc4709ace995500b71ce07ee276ef90000000000000000000ad9a38a36a7a97e00afdb7dce6cc8f9a00c521195943fceba00bf4d73cb903bbca00c333c84b52334f300bd5361d0f51203b00c116821288d42d100bb0be2ee339694200bd9b019e125f16000b73c1fb13853ebc00b9808c90b4655bd00b163a65c989e44500af49ebea996e82200a5487c52b30f01f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨317,114905,0xb70889f791b5e6a000000000000000000000000000000000000b317dabd71df0b9000000000000000000000000000000000000ab302029dbf983400c117fe8cb9808ae00bb42f7e1edd2a8500bf2f70171e08ce000b94f6bba8e3e09300bd197167f9a9f4800b710676e9e872cb00b9ac49510c6534400b34586648ce747800b5a1aa27687397500ad43ed76c5b82ec00ab615d2770475d200a12bf5ac1fda4c6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨341,113973,0xbd1b434bd22c62600b7456df6d7cce6100bb354f1106f466400b5548f7bee289f700b92078614f251a800b315230ba9209bc00b5b29144af7a2f300af39b9c9024743100b18faf6a3d1c66200a7c2dedc6593c9a00a748c7d899ba46f009bab0a150a0c9be⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,114567,0xadf9721f9cd6f8700af06879916da0ee00af0cf8724832b5d00a9c2a5c124de33900ab0dafbedd8266300ab26f6bbf4d31b93aa10a26867620b7f00a37bf4652293c7200a503c32df3287f300b923e429b52f85800b34beab1e6adf5b00b73be8cd846aa3000b157306da034c1700b520e15ee7d864900af115bcbb90a99b00b1a0e096e9cf20000ab3700fdd68022500ad53f3bbd84a72e00a52e78b277783fb00a31c9bd08263b75009921996d7cb7dc3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨236,115386,0xab0108b751aab2f00ab0a9e9283f48bc0000000000000000000a5dfc8950cdb03d00a71f8ca3c3dfcae00000000000000000009d894b7b2d40bd6009fd06fc79d695b500b527d0987d8199600af4d0bf59b34e9200b33e5262dddaf4700ad56bb1eb2f3e8c00b1230653d68769900ab115069bb20c7f00adad5f74a3785b500a73f6ac1ac67fbb00a988c69baaa945a00a15ac483ad38a14009f553ae49ada10b00954ee51189d9bfb⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨262,115446,0xa70fe98da09f982000000000000000000000000000000000000a319c02758669bc0000000000000000000000000000000000009b2e09c3710d78400b12c7912ce1220000ab504fb6b702ee700af43cef23701a1700a95b394df2a7aae00ad2a391a23ef4af00a717c50350868ae00a9bfc9fcb4db90400a3482b9f3088ec400a5ab5df0b416b07009d409fc718d1334009b77532003cbe34009136df542ec1ea7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115418,0xad3571629aad21b00a7583970897801300ab4d7dca593321e00a5636be83fc3c8b00a932aaecc480d9d00a31d0b3039de92000a5c671d666680fb009f3cf575f732de300a19b5b842c8822f0097c5aadefffcff5009752ee943c630c3008bb372bce9418f5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116080,0x9f00b3afdff149b009f0a5bbfb1bb80c009f10cd7a838193b0099c4ceccd504aa3009b0da224564d5f1009b2612665ab057e008f86bfa57af521100936712747526fbe0093ea07cf2c206b300a938ec857d9feab00a35ab5384c6072300a74da75f8f7151100a160f7a771c834500a52c89bf7b3d732009f1511fb35ba98100a1aa4d0c53e0c92009b356e275a5f547009d5497ea6c8de9600951e8b8e3b4b1e000913a436873953870081c21f54aa42eee⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116742,0x99f09653eb84600009b01c60013c5280000000000000000000095bb7a53bae1cad00970c76a474ca67700000000000000000008b2bec08df4db3f008f6750845d4859800a52da5823d5a6dc009f4cf66700fdae800a33ffcf04d805d5009d517fbeb6a0f6800a11fdb7921cb1b4009b084f10e7f89d0009d9f4f483cc4c5100972b3607398c88100996a474ac7096ff00912044cd846c657008775079d6facd1a00793a44366847ad4⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116809,0x95ec4df7fe6808700000000000000000000000000000000000091d7166efc076570000000000000000000000000000000000008727b03822f115900a120e2953c1dc36009b3ec935607a299009f328631acdd38100994371e851703c9009d1463c8650868f0095fb4803c4920fb009990a617023cef1009318402065bcef400955fb934f7cbfcf008ba1f2cc2d97466007d4380518ebf45e00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117076,0x9d13ec057d083350097302e76606e96f009b238bd8f1e07d5009532cf5e85962bb009903cf4932b87ad0091d711d81de9d9600956b0ef469dfc59008dd201592fa4d340091184cccf79cfe8008357a4c932c06fd0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118776,0x8d641c7bfc5aa8f008d79e43523c8037008d8639333e8dcf80087b94c918146b8000892c0966b8abdb20089531eda535377f0079a89ed8e437ced007f039fa063a96d9007f636aeecf0147e0099014c9589bfad3009319e173d970f9600970a2ba7f90f8c00091148ad69101d490093c4ff5ab89457c008d8ea04f961734700911e51f163dd99d00896bcfd0ac274ef008b338c3db4331cb007f9c0cf44c1c8290000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121366,0x892454e80842754008935e4a6ad2ad5d0000000000000000000833fcb39f63c68e0083cf51b24c667080000000000000000000753fd797d2d9aac007b0bb7371bce81b0093c40fe1e17902c008dea95cd5aa28d80091c86578b3ab6a1008bd3fdcaf8336a9008f77b18978df594008941838419e30b2008bccb1b7cb175ff008513d217279d5610087082f3a1b9115c007ba8e4ca1562f410000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123606,0x83ddef66b339d4b0000000000000000000000000000000000007f14fab18a63b1c0000000000000000000000000000000000007149cfada878ecf008f79572882fd1c80089962fae52ab6bf008d7581b0d19603000877afbd9e29d241008b2bba7f086aa4e0083f649f2d5fe7a8008766df0373ba205007f8dd6aedbc6af80081b4b373f7aba0c0077400c46c5fd7690000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125573,0x8b2e28fe6a66728008542f754289fa8c008925c0a0f5b10740083270ff310744c80085cacdc3cc42e76007f76fb78b695dcb008306fd3f63e1e470079ef02a2e40a32c007d397c70728bf04006d8a48221500dc90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3942822639415941998572616284925045033011444172471065010318378785

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
