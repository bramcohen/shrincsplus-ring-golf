import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,56,26⟩
def factors := Factors.ofNum 4291 5303 4473

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34d1917bca7bb900d34d1917bca7bb90000000000000000000d54d1917bca7bb900d54d1917bca7bb90000000000000000000d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨62,65538,0xd5ce330cb251fb4000000000000000000000000000000000000d72ce8a5b7dbe48000000000000000000000000000000000000d75e161a59d7a6b00d90cda196045b2a00d505458368e5e2d00d966d7fe59ef25100d55cdd9914e776900d9de64000ab672f00d5ceb4c28f881e700db3ded29774cf9c00d72e8b7d4d79b8a00db9e3ff1b464cfe00d76a361b85f136d00dbb660f81ab494e00d1a9eba69a633bf000000000000000000000000000000000000d72718b3db3fcae000000000000000000000000000000000000d780017c7a9dd69000000000000000000000000000000000000d7bdade2782c69c00d57bc0d6b4dde6800d54dd212094ae2700d5fad295138664e00d5bda14457822e000d751b012ae6ee1000d7276cab4d8aae700d7c03b15a88d11400d7821fc077625ce00d9221038feb36c200d7cd6091fcb4c2500d91eddc711c674700d1d537bba3aa186⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨169,65538,0xd7a20af8187380100d75937561b6623c00d7c66537018de4a00d77434d6559b99100d7da70a5346298e00d77958f51d7d5c700d7cae4379b8208900d75349f13a9a87e00d76338d2cd97ab600d56b18a4e9885b100d33e8e0b82ada5b00cf3c52ac21afb2d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69179,0xd5e4f9e50886d9400d5eba70ee619b4000d5f009968229c6600d52127f63d2796d00d5392516997446b00d546d037e41dd8f00cf3881759efdfe600d16b58183faadd300d1dbbe3e72deec000db840fd523b6c3700d7535680c1d7e5b00db6589efb328d7200d733c5bba64412e00db31c1a68879e1600d5f3065c22e15cb00d9ce5816b6e9c7900d54f7ca40a0ac4400d906574676c77c700d3104421a16574c00d331f3a10cac82c00c93a5d643e0236900d5e2525fd40ae9800d5e8ff89b19dc4300d5ed62114dadd6900d51f29aef900c1d00d53726cf554d71a00d544d1f09ff703e00cf2f7345523eff000d166d100194b5d800d1d737264c7f6c500d918209854ca4b100d751a8e45793f0c00d902e1f85bcc4c100d73239199d22b3a00d7bc0e2b18d9f8400d5f05ed6ee656ce00d7511b57725c8d400d54d7e5cc5e3ef400d57f3854e247fc300d30e00958e35b4e00cf9d2146c944a1f00c9286c853266133⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨591,76526,0xd3d4d0911f5934000d3dbb21ae6414330000000000000000000d1e4cb55dacb5d300d305fd3b7bcbea10000000000000000000cbbe3b0ca5da1f800cdd1dc8e8e0ee6d00d9f1ad0f5bbbdb100d5a3e363284ca0700d99c375e94780e900d5548378cf19c3b00d937cc1fecbc70f00d3e0708a8ebbd9400d79ab386522aa8400d312dc762d6214700d586291cdc0226d00cf4a961016963fe00cda6937b4784f5d00c56ead02b5c50870000000000000000000d3ceef4d9cb975000d3d5c8fc03f34140000000000000000000d1dca21b440917000d301d429cdb2bd70000000000000000000cb9df0415033fdb00cdc05223930084700d769bae38398a0000d59f77a986774eb00d72ccac00cceab600d550bf5602bcc1e00d5c867fa28510ca00d3da8211568cb2700d52df561ac5699900d30ea669acb67f800d31fcb3217ea71a00cf41639aa3c042800cb2cdbead0abddb00c52d8012977ad5b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨480,81806,0xd17cf63a4d8cbce000000000000000000000000000000000000cf66b81a909a9ef000000000000000000000000000000000000c96fd8964361a1000d7e7da11b0a963600d3918a63d5bc79700d778aa0ab7df2e100d32e383bfaec7a000d7059dd114d878600d182058795561c200d53603a31383d2000cf811de572d474c00d1f77e83e2a411700cb55e524888842100c9f46eb101c28c400c1624a052cc7915000000000000000000000000000000000000d17430a15194f55000000000000000000000000000000000000cf5b470e43a7068000000000000000000000000000000000000c9488fde87335b000d564379b62a2d5500d38a544a2bead0100d5144b5c576fe3600d32851525276c8200d3812257cf3869000d17932838c81b2000d1caf87eaaffe9f00cf756905160db9900cf76daaf3f0955600cb3ff1c896a801d00c767cc8adb45d8f00c12182515e446be⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨458,86061,0xd3256d189436a5700d13a1c562044dd800d1af6f5bdc7355700cfbc36f654c577500d11867a02ecb4a700cf02a837a5fa84100cf3038048fba1c800cbbcb44645a0cf800cba9e12ad51f0f300c701e2b5f32d33600c38878fcb8991fd00bbc6934e7632945⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨317,89949,0xcb2805c185d187700cb312ce30899f3300cb372fc9c7f25e600c774485db7d8c3d00c7b32aa76b5adf700c7d6ff3d21f42fa6ebf7ec8f44f77da000c1d94a555fec57d00c33c79b9e4a418400d314c3c55364c0c00cdb6c0cb2c4133d00d1801279d2b00e700cd258843db1390300cfce45f2f981dd500cb3b483b3cb5ff700cdc0d03143daf3f00c7edbbd50bbd0fe00cb030cae530206300c36d551211a3ad900c19541695ad316d00b94123a3b9239a300cb28bf90f54183800cb31e6b27809ef400cb37e99937625a600c7759c458cc7e6e00c7b47e8f404a02800c7d85324f6e352b6ebf8671fa2f4a18f00c1dbc80c8e249a000c33db8957bc039500d16897896c9f76c00cdb7a7ec110072400cff78719721b97900cd262576328f28500cf30a66deb00ff500cb3c020aac25fb700cd2af63a987664900c7ef0fbce0ac32f00c9620d07eb631d900c36e93eda8bfcea00c1118b59b71932b00b94477edfb3a173⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨432,92890,0xc75dd8918e9411a00c7682ee4efac6180000000000000000000c3c5e793ce5b2e200c506d97891565f10000000000000000000bd3b396943c7b0100bf3e7717ca1494f00cf5e4f501d9e14100cb120d3f1b1b28600cdd6c1a93a768e700c9629a27268b54100cd123951077da1400c76f610f3d1914100cb06da1a31588fe00c51ec7e74ca0aca00c7499693a58eeca00bfc525476e73b7100bf12022fab6df8b00b59df52b04b664c0000000000000000000c75f6307d6bad0f00c769bda7362436b0000000000000000000c3c813f11b4e1be00c507fd4744bbcfb0000000000000000000bd3b9d161f169a600bf3fb3eb954b73b00cdc973bbf0b054d00cb1332655ded6b700cd3554c0e7d84ec00c964168b1ceed5800cb6a11a2f8641ca00c770f2beee9cfea00c95df60e08eafee00c51ff45b64503c500c5bd2103280fbc400bfc69e36c20117200bd745a22398712300b5942a296003235⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨452,94203,0xc3a3a5fe124c542000000000000000000000000000000000000c127caf8eefb83c000000000000000000000000000000000000bb08ec185144ca900cba358d8b38907f00c746279f1528eac00cb165449754b9e800c5a13786435e42300c941830a3c8002200c3ad443e171f2c100c734c6f2e39de4c00c14d1c6b587abaa00c38b1622a414ab700bbdc1ecd1b190d500bb4da89662d9b2200b1d51975c0fcc28000000000000000000000000000000000000c3adcf71be0f5c5000000000000000000000000000000000000c1308231b14975c000000000000000000000000000000000000bb1930412794a7f00cde12217e13ce0700c74d5b432bdf09d00cd3f5684a80bdaa00c5aa7a53837f6cb00cb70e210e699fe800c3b7759db02809b00c96245a2fd1750200c155eb93452b22a00c5c54c4d8eb197000bbed999803e132f00bd7ed1c54b3a35700b1d1baba7ab7284⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨998,94709,0xcb1a66e38ff762c00c38dfab34ebd68000c974cc20ccdcda500c1fafa82ef5ab2d00c7ab46a3ce9957f00c103484445025fe00c59374d8296d2a400bd85d96eea80d4c00c1eb4f088599a1b00b7e1d47a2c278d100b99bf36be2ba1cb00af051a648a4cb6e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨581,100769,0xbd40796e69554a600bd4b05e8e0bc4c400bd51f381b349c8500b978b425e03f13800b9b53466667b69600b9d7ad650c1607e6eb1dc3258e6253ab00b3e9c1cff287f1600b54301828a4331100c5badfa8acdc3aa00c12d761760c237900c5125acdd38375700bf675c99762155c00c325f909119fc0c00bd56abd8abf966200c1019cd2ef3105300b9ed8d6b7f4ea2000bd1de6cacf380ff00b572d20bbf6a7c300b50c76b685b960100ab7c6533f4c9d66⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,101895,0xb97ea033612096500b98a0f9ae0d40920000000000000000000b5dd940b1f51b7800b712119a149b40b0000000000000000000af6af75b359876800b14cf0ee0124f2700c30a42f7261f2e800bd63ca555ae52b900c146e2512fc627900bba4f70a5a8aaf200bf5d99725525ab100b992074077cac8200bd38920887fee1f00b7299087ae7767600b97b17ecf7e7a2a00b1d34090a5735e000b157e864b5f264a00a7c4768a41fa17f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨356,102033,0xb5d8b6f9c0ac642000000000000000000000000000000000000b3405ac59e1ad18000000000000000000000000000000000000ad28f3e06ef2bc600bf3f0605102ac0d00b9a6f52d92ad06800bd87ef694c99cf000b7f5aa44107af2700bba5a860fd128ab00b5e349176100ce900b97d74ac3a95ff000b365d4de1fdc86600b5d50905b1e25a500adf60ce5bf0cf4000ad9393ed90c21c800a3eb7fcf20764a9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨430,102194,0xbb8486cd24fa94c00b5fe64fb86888c800b9dc463f9cdc5df00b52de8d63b6fef600b7fdcedb30627c100b3206b1ba8ffc1700b5c5224800d51af00af97fd75d35f34200b307ab7bac07e0f00a9de9f241a34d9500a9babf86cde568d009fdad8d08eac463⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨290,103252,0xaf3a1b2daec46cf00af444fe96f68e6800af4b03e163c0bb400ab6ae1b2541aa0000aba492ef0a2522600abc5723e5b937b76ea3abe6ff6e3949400a5cc08cbbabc81e00a73018f85066da000b7dc4b26b8ae1ff00b334562b1a4cd6700b72024e91a0e04700b1672c72114259600b52e0a4826f610200af4f94f554b765900b303604a77634c100abda4e4c25843ca00af1aa98a8e6897400a75d6f72279b64500a7014ca9158fd5d009d5a078bcb3e3ad⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,104083,0xab799b59deb52ec00ab84c395076d0db0000000000000000000a7d00d50e82c94600a909d0947c1a7590000000000000000000a161fd685c63d7e00a33f20842cd122000b51ce3ef0c1180700af6d11d0f6ae27000b35696c0b10909400ada73500ae3965200b1673174ad68d8c00ab8c894508304b800af3b18e6e24fe1400a920502568c46ea00ab7779a1917e2e100a3be12098dc87be00a35ac6f6ca346470099be5a0fcaf1fcd⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨317,104080,0xa7d5cae2c7d7fb4000000000000000000000000000000000000a53a08e255d14410000000000000000000000000000000000009f27b8fda12558f00b1566ab148da1ae00abb418fa0c1e51f00af9c945d19c2e9000a9fb67ba091adfa00adb3ab098e968f600a7e02c7c618ed0f00ab834b43c97824600a55e18e385c853900a7d589d002200ee009fe973ba4ca985d009fa33e311c63be10095f24a16b066e04⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104130,0xada2a7a2518b18f00a908843c562bf1e00abf7ea20cd61e5000a7335cffc0312b000ab091e6ffff26c000a520f99e928911b00a7d04944a437ef200a19440342042fab00a50be702da28f05009be19772a8349a8009bd3bdcd5e068540091ca1163b7e82da⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104757,0xa133c5a8ea0406d00a13d8fd114101f900a144184cc19c0b1009d5f0d7e3086553009d9630116607ca6009db55b54336779600951c55efe81aa610097a3a43beef94a70099175491f27c65c00a9ee6816dbc90ee00a5371c045ccc67b00a92655f9da9768b00a3649b5d874ba2200a72fdaf208512b400a1486bdedb2fba500a50101b4ba55367009dc8f1e80e35bd300a1133cff26f83a50099436a9ec36cdce009733e432f5d63560089d17f3d0284ff3⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105370,0x9d550e7b4081507009d5fbae18c554e20000000000000000000998be2885c2a1c70099cc3a8168b420900000000000000000008fe5af103eadde60093b23d6666ed18100a711b80d1a49bd600a157394caaeec5200a5442cad1030c02009f8793529cf4fac00a34dcb5d229406c009d670f35b1c1d9900a11d73dc538358d0099f66e0f4c4ad4b009d40d8f39ee9b1800954fe659c2763a8008f4647a9f83e2a300830c35d679d7d14⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105584,0x997c3cc82bc3c2900000000000000000000000000000000000095c87d2b464cea20000000000000000000000000000000000008be5cf2aa6359fd00a32c300a3020d53009d78112fb774c2a00a162a7899c4febb009babf1bec19a7fb009f6bc0568831a5600998594540e3d5cc009d33b3be362681b0097053249601fcba00994ad15f36cb522008ffafe48b829a690085f0660f5aeae2f00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106351,0x9f44a6c222082db00999579c3fa98e9c009d7b748dc77664f0097c711f972e5eef009b7c5b513913d6500958fcd5ffd4b4ca00993080c7d96e4c20091d9bcbaeaa2d080095152444fa5d51900891a4ca4a7ea1450000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108667,0x91495de7bb04dea00915bda15d667b390091665176060715e008bdbf00944cb54e008d3eac561b46d19008d6667cc63ce22e007f5cd2271dbd9a20083aa8e3a07d4b40008523f8bb08a095c009b4fff32af895a400959fd2f14abab0d00997d51e7b125d3c0093c1c8b2f81da56009768f8c091973d500916d73221f979b1009501ccfd7031b86008d7f81a35adffab008f4848cbe7b4d740085527eb0b9f30ca0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111871,0x8d1df47fbf2b9de008d2d915f0167dda00000000000000000008775d0f5c2c9c4f00890500e7d1d5fca00000000000000000007b06bf278fd6b55007fb7d9ccc4b170700974032ca8e208e20091875738b145b3b00955fadfff4d33ff008f97c3ca142721000933e8e8bfc2d36e008d37e9b1eb562e4008fb45ecfe411c410089329e6ec95cc0b008b2af49f135c66400815d0b9c071ffc30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114482,0x87ecb4499de8295000000000000000000000000000000000000835bf6dd8bb38d5000000000000000000000000000000000000770eefa9e08041f00931d071e215bb2e008d58dbb7575c71f009131857df83d0bd008b5dd9d23190e88008f0cc1a282c93db008901a429ae22312008b679fb9e1850a30083db0e9b847ac0a0087053a7030229a8007d06ea6ef00eaca0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116451,0x8de3814d460fab40089224cfa2a0cb21008bfca7d6315e64b00872052e3c3b2d960089b3e2cf176ae21008398dceb2df63a2008718659725c0441007f45113317ccacc008186f7baa4f0ce4007343e5e2af81b790000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 86124086881968920326166385334909014105411279259363659666477678274

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
