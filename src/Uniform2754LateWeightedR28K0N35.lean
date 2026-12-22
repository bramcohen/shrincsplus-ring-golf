import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,35,28⟩
def factors := Factors.ofNum 5247 9686 5916

private def p28 : Recipe := ⟨0,65537,0xd17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨436,65538,0xd7b8f08cdb91d0000d7ba49044b45eb900d7bb2b40a71bd7b00d7ee21f4a36f05200d7f8e3003db38fa00d7ff03a60b1ee2300d729eb567179c4000d780ab9d6285f0800d7afc12ea92346700db2200e80e054f900d717cb92eab780200db74ba607c3897100d76642e71cb9d3d00dbd3e5f3dbd704800d7bbc562ae19c7c00dd196928aa9fb7100d901738730780bf00dd2fca555f584ef00d7cc9210ddddb5c00dba58afae9dc8da00cffd01c3215e5cc00d7ba5091b55535e00d7bba909250951700d7bc8b4580df3d800d7efd40fb5929a600d7fa951b4fd724e00d9005ae08ea13bb00d72bd8d1a147c1c00d78299189253ee500d7b1aea9d8f144300d976b6bd600ba1f00d7189a7b5399c7500d9e1ffeb4d886e700d76754408a65b9a00db2ed64bb0f0be100d7bd256787dd2da00db6c94fcf6d250f00d9024c94b989d6900db876c31a454f9300d7ce7f8c0dabb3800d9f6e3462af357400d10d0d3bb3394c3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨589,65538,0xd7aeb9a3624e5ff00d7b1671450059e50000000000000000000d74b0ddd3d4ec8700d756c056310b3c60000000000000000000d33f2adda17158500d3ec751f9b9538300dbf91c95419a77600d7c92ba44b7798c00dd03578014df76d00d7d0a9921c614a100dbf82fbefd8506d00d7b33b820dbbca300dbbc207499b955900d75e45bece7b44800db2c765e09c9a7600d5350c3594eba6e00d521854a626225e00cd038358c8542b30000000000000000000d7b1b1b378c8adb00d7b4612d63032340000000000000000000d74d95b5e73887900d75950e2368e41f0000000000000000000d343d229a1b567d00d3f1b46bc2edf7200db4ac83116b5dc400d7cc04dfcc4b5f000db5460ff38284bf00d7d3ac7f6e2414d00db4b9b4d1074dc600d7b636fe1285fe800db25091dbdb82f100d760dbd03ac01ff00d98c4407490479200d537da5ef06ff9e00d36b9e59e44feae00cbac77075febf82⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨347,71943,0xd5e918d70c094bb000000000000000000000000000000000000d52164e895275f6000000000000000000000000000000000000cfd486f9de5e2bc00dbb09e6d231cf5b00d7759829c5d89e800db7df2ce9ebcd9d00d743b4ab915a2ac00db35ae35d81c84000d5ed0597e20749e00d9b4b154f3f164900d52e0399a01ec5100d7b6d70c25f001400d16a1b2d2b5f52b00d1309273e8cf89e00c77b8252b0ba5f0000000000000000000000000000000000000d5eda776deb534d000000000000000000000000000000000000d5237e0620e57c2000000000000000000000000000000000000cfcafd2934fd1be00db1df64c9f13ce800d7792e7b922e42300d9fac0b41e7ba3700d746d1b9b0c2cd400d99c3c7d5e41cf300d5f19a9bf1c244a00d924157ca8c5a0400d53030515eea1a800d7264734b97b56e00d1661c4da75582700cf86672407afaac00c75a59684053faf⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨452,79263,0xd940b90e8568ff100d5958f63ccd87fc00d90086a8ef60e9d00d53a7172c84d40f00d770bb103239ccf00d39d36531ac89ae00d5c245872eb41be00d1a0f35f5b488f600d3710ede269521b00cd4e98162d84c0000cb50464798a5bb100c3242904f709f9d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨493,84976,0xd10cf4e11ba128300d114447d3304fe600d11911b573dc9d000cd83656ed386ead00cdbe5b0b23a4f7e00cddff32d4a21a4d44c581d11a24b001b00c91892b2a64abf000c980262560dc5e000d7a13f712ad204800d3526d7c1c9e5ac00d733b457bd7c24200d1e3b9e7f90e8b500d58fc02d28b07f700d11c572b00686b300d3ab92a7a4aa52800cdf544835fd347a00d1202086548ed9d00c9bf89d22a727d400c7a66241e8fda4c00bf40fb0324fca6300d10d8f25f19927c00d114dec208fcfdf00d119abfa49d49c800cd84a5be9c930af00cdbf9b5aecb118000cde1337d132dc4f44c58b35a1e11329900c91a157fa44362300c981a8f25ed501400d716ff9b07adf8c00d3530e9158c580b00d59dc83927ce57600d1e4a73dca33ae200d50e0b99559461400d11cf16fd6606ab00d32364e88a2966e00cdf684d328df67d00cf8fb961c5c2db700c9c10c9f286b20800c71fc5b187d321200bf450f502ee9b77⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨585,89064,0xcd5781b0f32d25f00cd6083e838176f70000000000000000000c9eb973a3dd9c9100cb18fd4a76f63450000000000000000000c3207b94dbf466e00c55afad6bf2bf3200d52af042dc19a5200cfdbf8ded4719e000d3a44f6fb929d5800cf4388d6232d23200d30341aac134af900cd66c676095efd100d10a8ba93c728ca00cb306716aed977b00cd6dec0ac235c4d00c7025dc9d1dd3ed00c3ea99cc626756f00bb6863175aa4ea70000000000000000000cd590773205bee800cd620d3baa1d6940000000000000000000c9ee44111a8146b00cb1a608ce0702ce0000000000000000000c325b49b2f18d7300c55d871690ab52d00d3911a87a152b1200cfddd4427348ad500d31b9d7ff3791e600cf44d6273ea288500d15f56eb19f8af800cd685237af9db5000cf6bd0bcb6c084900cb31d27ee5348a000cbf8dd97092c72c00c703c85ee6bd81d00c352d63b19d1abd00bb68b409dc9b5d3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨626,91331,0xc9ad0ed9e76c8a4000000000000000000000000000000000000c73d7971766135f000000000000000000000000000000000000bfcfb2265e05c1300d185bdf50b4741000cd331fe4d605bd600d10b42a3eaee4ab00cb96fc2dcb0580b00cf410eda5533f4b00c9b60c6d357473f00cd416e247c148c000c7633f0f4609a5a00c9a879ce8bb281200c1e7c8a8aff231000c11210e77f79c4f00b757ef46823c5c1000000000000000000000000000000000000c9afd81d91ecadf000000000000000000000000000000000000c73fcaa2c00427b000000000000000000000000000000000000bfd68e5437e820100d105ef87332109c00cd34f7dd15153d600cf69575a1a1e00200cb997bc9c1188e400cdb3c9083b92c0100c9b8dd3fa7f1eba00cbb744b627d5c7300c765aae3f84208200c92505049eb537900c1eba26b79aec1e00bf7cf80d56585b200b75329fbc6923c8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨676,92877,0xcd4421d9290998000c97c0ae0bbb575b00cbb6e8ef57d830f00c7ed21a781c059100cb019ce818e969d00c5fff94a9b016f900c7f021e4a9e1d5000c37c934236063eb00c52a78bd5342b7900bd6b8835d53769600bb7414759a22ad800b1ff5f59e6375b6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨494,94773,0xc30180f330306d400c30a8fe456cce8c00c31082e81f1d9ad00bf21e521f04b58200bf57b5f3d0a167900bf765fcbe003e2d44b5e7cf501f58a2b00b93d24986b083dc00b9adad47da7430900cb1dceae37fab6100c5bb9da277ca93300c977316f665f2a900c517746a9a7bae900c7a57118d9d76c400c3149086c81b3bc00c5792f0f93b29b500bf89d506a12d86400c1843f8b990d69000b9f28c6f9337e4300b7df22f9613137a00af52d5283abf79600c30638dbf3e8c8800c30f47cd1a8544100c3153ad0e2d5f6100bf29e17df788b0900bf5fb24fd7dec0000bf7e5c27e7413b444b71c16138ce60db00b94a153d4e42da800b9ba9decbdaecd500cd5d4df92caa89200c5c22402c40ce8900cbca8c8b063d8f400c51bb086328d38900cb01894c9f9e94200c319486f8bd397000c7ccfb6429a2e9900bf91d162a86adea00c3da8129bcae43b00b9ff7d14767280f00bb24caef445483700af6f176e333c002⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨832,96392,0xbf165492d90ad8c00bf1fbda42050d1e0000000000000000000bb45864bab2e31900bb80aa2c142b0aa0000000000000000000b36969c536c0ecc00b591b427fba730400c73cb5342e5c60a00c1e81afd19b887a00c598f2d536ffe3600c12e4f1c2c9dbc300c3c49f83c3c7a6800bf264dc242fa4a600c197493be73f27f00bba82a4bbdd197d00bdd01e202ce87f100b7263a8d01635f300b51a9579970ab4400ab90ee409e4e6b50000000000000000000bf21603fcf6a2d100bf2ae53fe3711930000000000000000000bb589b603125e1400bb9463264e486f80000000000000000000b3d8745810eb44a00b5bae92ef9b30bc00c98311f6262926800c1f77092b04956d00c7f3cdc85597fce00c1385f1fc9bf6f600c714973a14f350e00bf318865d0dcb1a00c3f1c5a1163f50000bbbc4b46d29df6400c11b9d68c97153100b73c0d4bc79753200b7595d6efa7935200abf249fbdc5af18⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨940,96948,0xbb34fdec69cb267000000000000000000000000000000000000b78dd553ea15104000000000000000000000000000000000000b11f34f4a3dbc8d00c3563e2e6e9e53200bf0716758bc3d0f00c1b823f398c6a6c00bd44f2e9fdb188e00bfe757d90ac605500bb3d1d7c0181fcd00bdbb43dc4751f8000b7c8da78736094d00bb05160b9759e9300b31d4f0d77d670300b13f3da7ffcd50e00a7862b73099060a000000000000000000000000000000000000bb495425b2450e5000000000000000000000000000000000000b7b2ae99ea01662000000000000000000000000000000000000b17c725c7a310b000c5a2473eff71bff00bf14b4eccf3260d00c50cf6782babe4800bd5713d9fd2311a00c329cebeb18561d00bb51ab5a9a665f000c10edf47ebd527100b7ef21ef177e50700bd3f17516a9a03000b3491645acb63fc00b3862a7ab2c20e300a9062af59a7a3af⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1124,97056,0xc1c203d9b39a8d800bb30de317ba409100c120f9897158a0c00b97a7c1981dc3c100bf3ed690d22737300b7740f20a7e4cea00bd1de7c5573767100b50791ccc9b514500b93fa7ad4a9baf700af29ddacf0445fe00af7a38c3f982f9700a3dd5b9b6ca2500⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨647,116657,0xb55f055a06c674700b56cdbd4f12250800b575f26e729764700b14d4706fe60af400b18a6fee80410ac00b1ad4905aa05fab44a908d7e4eb24a7a00ab4abb120e6323300abc0d90a8bdf77000bf8af9829ce385700b9d3c4c0873df0a00bda5d802fdeaaad00b7de12c0e6b94ee00bb7f332c94b5f8700b57c238736fbd9700b9195bfb2e9ddc300b1c36606b84000200b3f87e26ccaf1c300ad04917727cd3f900ab1b8854e62649800a121eaf4b7218ea⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨291,113970,0xb16f220f1551d1900b17c878335378890000000000000000000ad7729310c2980d00adbaad973b7c1f40000000000000000000a56e1076ed7d2f700a79645ee2fdd01100bb7f569d8883cdc00b5c3a0a881ec05100b9a31b0cc55d42000b3d95195dbfe5ca00b788b59670ecbde00b185e34db32789400b52f3881be4124000ade7c37437d04ac00b13086f156b801700a92cf19d4d384b700a7372ce714eaa15009d455e87b982a38⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨312,112278,0xad941754a6f4b34000000000000000000000000000000000000a9c860ee18033cd000000000000000000000000000000000000a3170b531de3ae600b78699ead4986f600b1cbf4593ef5cf400b5b22ef9eefd5c800afeb2cec8f65d1e00b3a028d52d53f8500ad9f3265749a6d100b149ff0b904c76c00ab05f815ee1117a00ad5516d95cbbf8300a51ab6685ab255700a358b6565396ff7009932f27f1bd575a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨335,111511,0xb39e9c58606422f00ade609906b502f600b1cfa064a526a9500ad04fe707f3f31f00afbdaabaad31d4200a9b8b896465566700ad5c8dff06bd82f00a70735f6ab8dafa00a951d8fddcc68a8009fa607786b8e517009f4c5ce5798cf5d0093e56030dbb1fbe⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,112245,0xa5a3b7af39e55ef00a5b3501a128a51200a5bd8e3516de76a00a18bc03b05e09e400a1d630aff55620400a3004d65f151c60449914301dfe7d3f7009b6e96bdb57a2dc009bf13b1fc86e8a100afbe958fe0b94f200ab02f955f3279bf00adee430ee7c692e00a91264e5fa5060b00abd128be6000f6d00a5c488a15ca05d500a95c62be8d739ec00a30dc27b46e464a00a52e6578e304de9009d2097aeb6d4cef009b345a60058c3b30091447688c812df9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨242,113168,0xa1bb5d88ef19a8d00a1cb0551320ffb700000000000000000009db7662215ebab4009f04643c6c10d77000000000000000000095a251f67419b7b0097cc82f41a2560200abd795b123f764e00a70ea4a1664d62c00ab032d27b41144300a51d0b6863eb17c00a7e708fb98c816300a1d5f2a7a4e726f00a574410c1ebbe10009f1f93cb54379a600a1689c8885d938c009952823615d4bed009776a67c4394b04008d7f19e0c555cca⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨264,113291,0x9de66c2689911cf0000000000000000000000000000000000009b0a88e92d3e373000000000000000000000000000000000000934732c1ab07cfe00a7f257cf82862a600a31c36874e4136600a71220bba5dc01900a12c219b73dd4f200a503481d9b643c5009df3a06ac76404300a192dfd483c99e6009b32ed2c3589fb0009d94c341f7bc19b0095451c431d3db460093a7b889bfb3262008971a96c89c8925⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113302,0xa50abca28051312009f2e519fcd6833400a3255b48ac15bbb009d3f23ce26bbaa600a114e5d562542c9009b084a55e2a0e79009da8712a76035ab009734e38f6e9e38300999489d086b1191008ff3d0b8573b6ae008f8d387a365f04000851a6d8be778c11⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113963,0x95ee821fc369f9e00970035239b5070d0097062ec18e9c60f0091ccf4c748101750093109b5dd5c43810093286c564be0c390087cdce1de48d8ad008b936cbca0422b0008d11da2ca649ab600a1176aaa66eb8ca009b3b69fb4310c42009f30022260c88640099485227222a60a009d192b08c58b18b00970a23b7639c5bb00999d6a85659f31000933763fc957d9ce0095606cc9cd802d0008d3f9b4ba55566a008995d64068ba651007b5a2ba8bdfd0c5⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114623,0x91ed6698c731ec50091ff64b38586b8300000000000000000008dd31402c2e59b6008f17d305e94ab8b0000000000000000000836a1815024fc4c00879603ee86b3900009d160396bf87cfc009738a77fb8ca0f8009b2ce82af052ffa009543fce711c79dd009915d95601c8e84009305e4a44bfefca00959f0ae35025596008f3642b709579d300917f3834dd8435900894360457a40eed0081168464e3cfc6800731432846588411⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114717,0x8df6def5ef872d200000000000000000000000000000000000089fa75c6d9d38400000000000000000000000000000000000007f65c1d5d54b115009912a94d7f6d2f2009334c33adc2dbc100972937d9a46681200914013e8988b3d6009512ca62fcbfe6d008f02b4b1e7e807e00919b32c8b7fedb9008b2a2e8ea261881008d799e4d025996f0083d87dce284acb2007718714e4dc373200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115080,0x950e1d5b940749e008f2f3d4bd85bbaa009322b98aee7137f008d3808cb0d30dd60091090e4d401045f0089ec61135d9989d008d7cd12a19b6fbc0085fad591bfa85820089306d1c8dc6084007b9fc76982259480000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116924,0x857c37fe56fff65008592fbf142ab18100859fdfbef9ee8ae007fe5b826f2b59e900814933ccdeb204d008173b5e0cd279b9007300e07da44933c00773a1f33aac96ec0077ae06447aefe3d009102565ecb4ec5a008b200855aa1329c008f0fbcc8675bbc600891fb4251a78e74008bd7f0b6af435f10085a8a82a4bb35c90089318fab311399500818e90a6929c4ff0083533ce9d19cd060077f28b9c7b6ef890000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119693,0x813c34ef85034ed00814ec57e63a68a000000000000000000007b6613df264cddf007d01545ee90d09c00000000000000000006d82fb2de28a57a007343e9a4d3e5e85008bcf14710fbfcef0085ff0e70ca5fd620089da5d1b511b1930083ef25d52380f1200878d483a54e275d00815b0f585d59e940083f137fb5bee13f007d31830a5135689007f27263e76e549c0075010acd80e7b9f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122071,0x7d057aa06d06126000000000000000000000000000000000000773b3c5a182350a000000000000000000000000000000000000698f0afaf229a9b00878894ae8252c4a0081ad805adcf3aa4008589bb06c5f9891007f9669e1ee0b60a00834103119525477007d127aa4370b369007f881a8460596860077bf93379a174a50079ee20c51ee912c006f833aebeb839c10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124081,0x833e9109a1a76ba007d59fe8f7fe4093008139aab358cc019007b407a81843b65e007df1ba95fa4558a00779f5ef90b881f7007b23523efb9c7b600731cab0b8d8b87a007566396fb09a2e90065dd0bef059a8340000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 412118990423581024595597023031565368284084137244730921193306514

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
