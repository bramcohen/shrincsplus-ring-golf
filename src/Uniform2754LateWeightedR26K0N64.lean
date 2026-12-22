import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,64,26⟩
def factors := Factors.ofNum 4270 5170 4433

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d344be6e6c093d900d344be6e6c093d90000000000000000000d544be6e6c093d900d544be6e6c093d90000000000000000000d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨50,65538,0xd5d307d97beb7b0000000000000000000000000000000000000d7304d2833ecca5000000000000000000000000000000000000d7634f5a7e7e0c900d90f97ecccb80fa00d507ed5fe0e848d00d96a83fef38a88d00d5606d141e5397e00d9e35ea6de6b5af00d5d3898f59219e200db416ab9ccdd38000d731efffc98a9e600dba399fb98adced00d76f6f5baa979cc00dbc05b0a8b393a400d1f86f1f875d275000000000000000000000000000000000000d72224010635408000000000000000000000000000000000000d779da1beda08cb000000000000000000000000000000000000d7b8057ae3070eb00d576012fce44ad000d5481eff81f717b00d5f32ae002b22af00d5b60ab4e29f89300d74ca582be1bc0a00d72275dd5ca0bb100d7b9cb9b540533200d77beac64a5963100d91e791afd0d18800d7c753605dd0d2d00d91e8a5dc9b120400d3108ccce4ba479⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨145,65538,0xd79f6ed39ede83100d756d1ed900c71400d7c42c76c1aafd200d772374be1ea73600d7d95723263790300d7788c246c4f16400d7cc582a397346600d755297015eac8000d76a3e8270c59d900d57a80dbb7a243100d37aac6b56e947b00cf92072201310b2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,68951,0xd5f1a66c89db24c00d5f84ff6b5fc69e00d5fcb01d09c661500d52f98d40da098700d547b7db47dfea600d555764dac234fa00cf7adbb59a4301d00d1954ecb73c54b600d3053cf3a11059400db87f0c7299b9b800d7571e3bea5b37900db6ab1b2d4a9a7400d738c1839247a9100db385cfb94e23bd00d5ffab4390e6bd800d9de4205d32390e00d55e2efbcdbf37800d917002b0ee7a6400d32917946950d1400d382eb1a831edee00c9947abd9662b8e00d5ee6a815d1871800d5f5140b8939b6b00d5f97431dd03ae100d52d23dd473399400d54542e48172eb600d5530156e5b650900cf6f5c5e1e83e6800d18f8f1fb5e5bdc00d3025d1dc22092800d913c4d73596fed00d75516c654e085000d7ffe242c9e4c2f00d736e0d25cf3a4900d7ba0ce35421d2400d5fc6f5864240a500d753af6d8cc335d00d55bba05075238700d58cac13e0c769600d32637be8a610a600cffc5a339440ee500c97b3e2f6886e51⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨623,76104,0xd3f129348404a9500d3f82f911dd197c0000000000000000000d307d93e5ffaa0800d31c104e3e200c30000000000000000000cd144c6e00fdb3a00cf0cc2c8885a76500db01d5c7ac53d3c00d5b3f640552573700d9ae0b4bea10c7000d56443904d759ed00d9488d1132eb05d00d3fd070f703563600d7b75c9570cae1f00d329555e0e7c9bd00d5acb1e60b6ad2000cf750fe7c6cdabb00cf0f037c04db39400c5e3ce80978210c0000000000000000000d3e9c0ea24fee1a00d3f0bdb41d2a0b10000000000000000000d30299e6257b8c500d316b7bfb2c4ebe0000000000000000000cbfd2af3e8084fa00cf0104a82747a3500d76d443411d731e00d5ae7decded97b800d731c4a22cdb57b00d55f92e56fc16e700d5d48ca4a7c04f000d3f58eacd646a5b00d53aa25c1d0cf2300d323eccfd5b745f00d333d375ddcb4fe00cf68c7113be2b4800cb777441d5eb79a00c5852726f8ce1e1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨491,81288,0xd1a0cef057d1cf8000000000000000000000000000000000000cf928cccfb5aff2000000000000000000000000000000000000c9d0d179043674a00d9043eb4e6f895100d3ad7b17498668a00d794f7233a2d26300d3460599df9705400d71c54385e2c30200d1a61eb7e40d24d00d556387d3f66b7500cfae7c7a8df359300d31dd64453b89a300cb95d148ebaf0aa00cb49c0917dda50d00c1e77506d23cb4e000000000000000000000000000000000000d19559beb4e7720000000000000000000000000000000000000cf83445bff41cee000000000000000000000000000000000000c99a0670b4da9ee00d572588302d828c00d3a44736cb2cbe700d5216e24d80b69700d33e6c0cbda0faf00d397c77c1faf51f00d19a98af67a794700d1ed79a7946e55900cf9edd98904a98c00cf9e4ad66c44b8600cb776016b1643d600c7cd6ae2872540900c1840e5ea678cc7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨425,85506,0xd33a3e0a245f9ea00d1582ab41212c7800d1d1c553df59d0000cfeadfbad650c9000d1324c3c5566d3f00cf21dc2740804ec00cf5251aeac2ea1e00cbff27aeb2dc06d00cbeb2c40878ac7800c74726ab350186100c5080be9bf8273300bd49e59abbe4832⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨292,89309,0xcb57eeedde4393800cb6230b8bd4f34f00cb68ed445bd626e00c7c3690280ac6d900c905d868820128a00c91a70043bde4ca7ec108b093beabd5400c335a348570f10600c39ae8e528711e700d337544057383de00cdeefd17082be9f00d1b3c538c973ba400cd4e6fc9181782f00d109b930844a6c200cb6d84303113efd00cf07a27037e82b400c9278130acd748a00cb404cdbc9187af00c3d8e395f79edff00c321e81864e5b7400b9e653d9a6e1eb400cb58c82094984a300cb6309eb73a3eba00cb69c677122adda00c7c4ffc11bff50b00c906a3c7cfaa9a400c91b3b638987be37ec10d911a0ad474900c3373f217d941c900c39c84be4ef62a900d18fae1d1db8aa700cdf0062f44c3bc200d1196996a8c185000cd4f255c23bb5e200cf58f513e3201db00cb6e5d62e768a6700cd59b3b11d761f400c9284c8ffa80ba200c9ad8e33722d2da00c3da7f6f1e23ec100c180dbb6cba897500b9eb266d2a42331⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨402,92102,0xc7a655bbcc47eb000c7b23385d1b53470000000000000000000c51f737c5885dca00c549a77dc8368e90000000000000000000bdc53b77f89cd5100bfaf2468351e7da00cf96cb2cde9d79300cb3f5ed6b68cb3000cf142c767e8752800c9a234715be217800cd46e4546c26dab00c7ba751f8c4e29100cb4121b222ae7c000c565c2651ed196000c7a594f79f26eba00c12de321ceaae8700bf995fb339c4d6600b748a736ec3ebf90000000000000000000c7a81f534257dc900c7b4022316c63160000000000000000000c520a7b55af7b9c00c54aec04bb4bb740000000000000000000bdc169b5170891900bfb00e73ecf37ca00cf05afbc853790c00cb40b5e0ee1341800cd6580fe061a09000c9a3f14dbdc57a000cba9070662d71a500c7bc4728d4a59fc00c9a4c8f82fbfc9f00c5671144b3dbf5c00c717a6d4f24800a00c12e7ef936a073400bf11bd637621fc800b7340c45c0c8096⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨465,93279,0xc5073e4d1dd2fae000000000000000000000000000000000000c183d510dbaf987000000000000000000000000000000000000bb8645e64fe834300cbf8a7a57dbc4e400c78a238cf8ab0db00cb52edc74ca83b700c5ff0a064eac95100c98e63ddccc788b00c50ced5cb93967300c78857b5ade3a6a00c1b0c16c95e001100c505bb7164e65fe00bd4be089e3d048300bbffaac2ada76e500b37a89e9313f6cd000000000000000000000000000000000000c50dff224cd8287000000000000000000000000000000000000c18f7fe13cc37cf000000000000000000000000000000000000bb99f86cf42619c00cf1d6890100427200c793924894c14bd00cd7f5d13bda509900c7059eb5e2aa36a00cbc29ed590f071900c513b2cc160bc2600c9bbc7b56f7fcf000c1bc879fcc2edbd00c7280bd472b0d3e00bd57238d8b596b700bf215fcae9c5d8d00b3701f8bd0acf72⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨962,93705,0xcb5c18c72708e8b00c3f589e22c3b06e00c9d14c2be4fa11a00c343f8b8216273300c90f8207aa6e26700c153313a31adfa700c707187888b317600bf09380581217d800c34efd13cb41bc500b968bfe71d9650d00bb46a5938ea881100afc21ba6849a6fb⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨592,99328,0xbdb1d781374c25800bdbf70a5e9f71a300bdc85ef6a6fa61500bb0cfedd0a4a40600bb35c0cfc872f3000bb4cf9eed8e06cc00b377cabacaf783c00b57c1476e2bcf1b00b5f07f16e1d0f7600c71aa5627ca888300c18418b5d4c6e2d00c56405098d66a9e00bfd73e3a167fef700c38657ec73c5b2f00bdce749d666bc3600c1616dee262902600bb5bb67e6af36a400bda053fb677ad6b00b71bdf459ed6e8400b5b5a63712ada5a00ad5199ec0d7f34a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨318,100440,0xbb0f2821e3ff91f00bb16c44f03edd530000000000000000000b7654c5cb26c07700b7960d5bc4775b20000000000000000000b12893e1045d4e200b30b87d21abb4bc00c363ec1b9d4798100bddf8d60b18c48900c1bc39ea289f8f400bd20fd4aa77432b00bfe622eb4cfac8900bb1c10bcf33a64200bdc09f9fa6c5f7700b7b67bbd97e2d4900bb1e5fa57826c9a00b37107a0f83f20500b3271cc725d8c4e00a99def59c5d4ad9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨371,100589,0xb75de28a736bc66000000000000000000000000000000000000b3f155a850db085000000000000000000000000000000000000adf986bc0b1ab3700bfbeed1b70d1fd600bb2a9980d533fd400bf1706c9345031e00b968a076cd071ac00bd32ebe1688117e00b7652e152ee4e3a00bb1df6d2fcddd7200b51341d5851e9e600b76fd2cd00ca95400af9f412c316f46000af6cd7501be3b5b00a5d70c6591b09f0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨440,100813,0xbd1d175fd79b6a900b77939f64b333d900bb62eb6d20cb51300b5c601c21e4482300b98402811bfa5a600b3bd66e6e879d4600b762e050859e61d00b1488a77c0a222100b3b07188039f21300aba3d143e39af1200aba699f6fefcba500a1e331e350f9179⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,101910,0xaffc8c6040f694200b106279937611af00b10b549375f4ef500ad340c0501adb1800ad6281326009cd500ad7cf9c453ba5b17ea59ae814e84988300a7a49afb89d47a000a913480be25608900b96db133718d76b00b3dcb0e5b76c24f00b7c12a89306fc8a00b31a5c2ff3b06ee00b5e0d2b68124c5500b10edb463a4f02200b3a9392427e052f00ad8dc5ef7043d3200afe8118e030e6d200a93b0c8859099c600a7fe9b03f26ef93009f6fac64b8468b3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨276,102763,0xad3f17d46fe481f00ad47fabf64ba0c20000000000000000000a99bb11470577a500a9d360f7ea5001f0000000000000000000a35971530b553ef00a52f66eba3569eb00b5c951e4923f9a700b126eb40baa7c5400b517098807794ea00af5b8ec8a9d3aca00b32a9f21df6837b00ad4e2a6b923e20400b10d703ab060e5a00a9f86b1cb77608b00ad5039faf34541e00a5a05c268d96d1300a56230ad516f261009be5ead35cbe98f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨334,102794,0xa99dd3bacb17796000000000000000000000000000000000000a7211cc8bc8cfa4000000000000000000000000000000000000a12c2517268adbf00b31f6c44203efb000ad70324b1b0624300b15f4d04ae1f88700abb34e13d9ef9fa00af7a65497810a9900a9a662680b90a9e00ad5986a020832ba00a73f9320d619a9800a9b524ca4f456c300a1e025fc8f3bc7c00a1c3f4144b33d8300991bb3f804ee716⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102888,0xaf6f690f5b219df00a9d2b5f4198279500adc06521530f11c00a913647201dc7fe00abe11031b2100f500a7096a3389d8c4000a9b0cb0d89af1e600a382a4de316ae4500a70567fe5db31ae009df792be24860e2009f09e75a261852000951676b827b7f84⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103508,0xa326fce0398affa00a32ffab47c98dee00a335fad48013f6f009f604aa621c8303009f950679f2ccc2e009fb2d635306930a009745dd9dbb8abdf0099c5124b606eaf9009b2b37ce0cf02a600abc368934ed501a00a71d8a20b7e53dd00ab107e346ebc3cb00a54c7aff7f1a0a300a91eef900eef89900a339f419a6ce07800a5f373f7873a167009fc5926141c581300a319a67f39e3c65009b5950fdf3409d100997a9a15796560e008d4d37c2dd98686⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104126,0x9f51bfe2801e08f009f5bd3f9039f72200000000000000000009b99ed7046b4d4a009bd8bab072d8a84000000000000000000093209b276ae94230095db79ecbebef7100a902a48f35e2ba400a3460259539466a00a736895fd0f305f00a179b7c4cb8ebc600a545ee4ba07635c009f62bdfc57dbffb00a31e308ba8d69af009d00f140b5b2302009f4f86f9a43189700976b3b720f2a8f60091cebf7b82978770085aec4e55ecf0a8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104406,0x9b82dcfeff7c34d00000000000000000000000000000000000097e14f1c025a7300000000000000000000000000000000000008f229fab9b5d28500a525193c3a489b3009f70fe8f49feb1100a35ea951bcb13dd009da9d76d1e8ea5a00a16dcf544195cdb009b8beac46fd9cf0009f3c51ac85be68f0099116175416caa2009b5ee9175b6973b00931629f2dfb1aff00898e85a8846caa200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105330,0xa1463b363473757009b9931b0385d2ba009f815fbea7a98690099d0b098634d906009d87bb6cac07ad700979f6e4812b86b9009b3f3e0fa44a9370093f984f12684d8100972a0bcb446569d008b51c1f5c57f0170000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107813,0x935d0a6d1382b010093703f971f1c9e200937b1fb464ba267008f030362a4101df008f5921c343f08c1008f83879b93f01780081a158f344033a00085fe5a6ec76ca8c00875d547acd1d1b8009d5994721db634c0097ad3731c65c0d4009b8b9e236d5d5940095d4cee4ca2b7cd00997aed2da6e825400938288be62d8efb009712f3cb1299606008f9e508b49a74d600916a1a785cafd89008794fe2ca5d60100000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111146,0x8f33a37dfe2d3c9008f440a082963624000000000000000000089a1033b4eb59f0008b1fff54864138e00000000000000000007d3a5d22216e36e0083072152810137b00994f70d1603f53500939b3689ea1a19900977319a168d10c50091b00390fd87ba80095539cac703bebe008f4ee8d56d20b7b0091d84ff13dce250008b50f0f910b4dff008d4f728d4631f370083a19db1c59bccd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113800,0x8b0d2c7e4fff70a000000000000000000000000000000000000858bffbe75688240000000000000000000000000000000000007944298174832ff00952f574c4ed357c008f700ecdb191823009347652f8dca4a5008d7863012339b3700912301c4b33676c008b19295d37a97b3008d8bd422402473200870a98653028f3c00892997e75504f3d007f3a90ea12534ae0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115734,0x9105522be3b2549008b3ab9da72e53a7008f14e8647e1b05f00893b4268cbb5e15008bdfecc024210410085c62ab5a7b361000893a2a44bf362a90081763191692d7af0083c229e1fa64f5b0075838744542660b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 282564005850314903732583467158171335876582927169762992747419686922

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
