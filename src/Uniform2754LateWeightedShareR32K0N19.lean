import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K0N19

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,19,32⟩
def factors := Factors.ofNum 6013 12181 6745

private def p32 : Recipe := ⟨0,65537,0xd1de344631593e600d17e9038277a98500d3de344631593e600d37e9038277a98500d5de344631593e600d57e9038277a98500d7de344631593e600d77e9038277a98500d9de344631593e600d97e9038277a98500dbde344631593e600d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨1215,65538,0xd906b72408f4b0200d9078fbd433c1d000d9081dfebab884600d91e58f7c733e2b00d9251c110f307e600d928f66c4fb8b5600d7217daa3c2490300d78e9688a82d07200d7c9ccf57b8910f00db60de611a5023a00d7541761cfe40b700dbc2b1e46d0710400d7b0698f6603f9000dd17e4109cbf3b200d9087ee9b49fe5600dd4a2acd7cb1ded00d92b68545bec74100dd54f67232c191f00d7ee0a0a8e60b4c00db969dfaf017c8600cf201c336e80bf000d907d57e32b5fe800d908ae176cfd6b700d9093c58e479d2c00d91fbcfa7822bc500d9268013c01f58000d92a5a6f00a78f000d7249891319c22f00d791b16f9da499e00d7cce7dc7100a3a00db1ec55d0dabd5e00d7555798c069d3000db6ea31acffdfd500d7b21d1a596117000dbc7f68434c33c900d9099d43de6133c00dd0d4c6fe782cc200d92ccc570cdb4da00dd14b385c5768d800d7f124f183d847900db2ffc28cf6be0700cf4a489ea434f1f⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨1263,65538,0xd7d7b4829f6aac100d7dae775d52617a0000000000000000000d75b533406a2f5700d7690f0973824e80000000000000000000d1ff6fe1de71cd900d3bf69a056fd7ad00dd200cef3f88e9300d903d8ed1440b0d00dd23f23c7fed13000d9045ae6b890b9300dd169b2a9a12fb600d7dd17381cac29d00dbdd659f14532a400d771e5c7b23c7f200db32409630f64e400d526add9dc64ff600d3316f132a0b35000c9af3f992266d800000000000000000000d7dc840b1dc7a3400d7dfba4ded0fa100000000000000000000d75fc22cdcd974d00d76d8c479ab0a780000000000000000000d30b7ab59d515a800d3cc213ced02e3200dbdaca6e066c07d00d90609c4c3392a300dbe2545ad5dbfeb00d906b7f773a8e8d00dbcd70719b87af800d7e1ec51ab62d8a00db8cbdb23942ec900d7766c141ce043b00d9fcfcaa2bba11c00d52d5494774a6fd00d1e1372f0264b0300c99c111eb461fbc⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨490,72870,0xd5ecf223e70c448000000000000000000000000000000000000d5139d434ba2d1e000000000000000000000000000000000000cf3dac161d52e4d00dbcaa1d96b5d04900d78a515b89852f700db8eb035f1c452900d74fd7e958926ad00db3c121b9c1f3db00d5f14c0d69622cc00d9ae235f530247f00d521610fde4801f00d790921ebca5caf00d12314a8f491f3e00cf0175b1c168bfb00c527081519bab16000000000000000000000000000000000000d5f5f8e7d05098b000000000000000000000000000000000000d519e2f710c4773000000000000000000000000000000000000cf4cef75480e11800db7d95b4584f85700d79023ac362ea6700db4d002497e3c9400d7553cee897c4c300db08f3bb200680300d5fa5d2d3613f6e00d96a90d41fc11b400d527c8c1c6f7b6c00d753012730d383a00d12c5c3ff2ce86f00cda23b692c1e7f000c52cb6078782cf9⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨824,80496,0xd98ef877d7873da00d592f465db84fff00d9390479aff83b500d5326ad25f5d1ea00d7b4d9a36bdb5e400d38565b8b34450c00d5fc1158578e60e00d1705a25fbf636900d3757a5e6e5cf8500cbc14f8e99d8c7b00c94c5071c88b69000bfa7d32a325ce9f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨860,86530,0xcfcbdb4c9038a0500cfd9a2c8a64f45100cfe2af88ec10ecc00cd25da27a72bab800cd59f07fc42f12f00cd779e39fb4e31300c369ebca1adc2a700c757e5a8b3bd38b00c7e2fc03fc6873f00d783bd13c4ec01000d33857883a5fd4100d717b46837331e600d1b34325eecd47c00d55f1028692415a00cfe8d9ebfd7034800d3620748982b13e00cd8a7378cbbe6b000cf9d6e3341bab8900c91c0db3791935600c548d3644eb4bea00bbe8108d8349bc800cfcd7b270f3833600cfdb42a3254ed8300cfe44f636b107ff00cd2778a37a7d4d600cd5b8efb9780b4c00cd793cb5ce9fd2f24c37e8094afc130300c75b24c511090ac00c7e63b2059b446200d746794f790a36300d3392f732bd1ffe00d5d9e051732dee800d1b484d4da4ede100d52afe1db67487f00cfea79c67c6fc7b00d330c0183d48e9000cd8c11f49f100ce00cf6d62573c539ea00c91dad41a7bf1e900c51c5e7ef17c76f00bbee6f8ee2727cb⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨897,91126,0xcd08e01a8d1e45900cd10d21f7aa321e0000000000000000000c94c6149f9b436600c986af372e599dd0000000000000000000bff13f8a5f3b7a700c38655a0019eede00d3ff1a414f7520700cf933c429275ad700d35d832eb9fe42c00cf097da0ce1b72e00d19d487a0dec49500cd16596cb8b540300cf8dc0d9caebb5300c9ad975badc97b600cbe2f15f603965100c5320baac78ccf500c175c4c2ea252a600b9061013762a6010000000000000000000cd0adeba93f1cc100cd12d58e6d9ac1b0000000000000000000c94ff28c0ae1dc900c98a61b3f6a12900000000000000000000c107942418d9c2700c38d9cb887e994e00d3afec10ffd5d9200cf95a1576e31bb100d32945b9b3c6b4d00cf0b2f43fb50a2900d1613c474f93d9300cd1860224a3112800cf56f58fed5f54500c9b15eee8484c2100cba71937f8d7c0500c535fd8d096fb9e00c1424b5faec060100b90af46c903487b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨951,93770,0xc92bb94b1d17f3d000000000000000000000000000000000000c58a4e506e54a89000000000000000000000000000000000000bd7948212f30c0a00d12f6c790ba80ba00cbd929d028273c800cf93724a13cc8fd00cb2e9db577153f500cdcf2efbc51f85c00c9330d9a05f35a700cbb291c34b730c300c5c51322572659100c901c21cb6803c200c1001c60cf9541600bd85fa33eb78c8a00b3b5311cbdbf847000000000000000000000000000000000000c92f58e33b3d35b000000000000000000000000000000000000c590b13044c8773000000000000000000000000000000000000bd910f7b6a26f3800d100f0392aebb2400cbddc709ca9044400cf57dbfcc265e9d00cb31ca206f8b1a800cd8c8f67573347600c936b72697ad40600cb7707a185392e400c5cbbc53708dc4b00c7c31aa2d2be41800c106a5d0b414fb300bd51f8a2cb53a3c00b3c37f44dae2c48⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1031,95444,0xcd209d31c568dd800c90b39132ae304400cb7ae78e62f200900c74eddc276d477c00c9a936c2552519900c548307e24153fa00c77fe485a101e7d00c1b8ffced16955200c39c974e53b3a2800bb27f1020794acf00b922833553e8e0200adf86643483cd0d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨833,97358,0xc128557196f40fd00c133f274c89afd900c13b930bb5f5c3900bd22a49190cdb8600bd6100bcc8afdea00bd8488e72d614fa24b3292000ace646200b5dc48bb9988c4a00b749c0b90eeb06500c971ca7cc87926b00c51bd1be1810df500c7d665a14f0dc3800c358df1e384f10800c5f80935882d60d00c140c554f9a9da400c3a331b914c147c00bd9b1500e8beb6500bf6c54aa016e63300b781d1c29ea28b200b3f87c7cdd4e34e00ab40df45163e7a600c12c0252e7fbac400c1379f5619a299f00c13f3fed06fd60000bd28812e1e3183700bd66dd595613a9c00bd8a6583bac51ad24b3573c0a0993b7c00b5eaba1a43e36b300b750f968641859b00cbe95e3ef22c93d00c51e68a49d58a5300cb3740d73032f7600c35c3bf68d8012800c94d82f7efcf26a00c14472364ab176a00c7155f929affb3d00bda0f19d762281500c1e2246a9ab4dd000b7890a71f3cfde800b74dcf3f0edf13700ab4db17e3f6ba87⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨893,99170,0xbd1fccfb96091bb00bd2b1571a9dccdd0000000000000000000b91d372884b7d0900b95e1d8230dd6c70000000000000000000af93f2eb4559a3a00b315dbb345f503800c5743d45d54e73c00c11b761a685cf2600c3d0c0c2bfc6e8800bf51b1bb5143ac500c1e8a50ec02c4e400bd32f71f987552400bf961febb94e01000b98995718fcec6c00bb8a51d7efe2e4000b3aa1cc6c3eb48d00b114338e522f3d800a765756bceba03a0000000000000000000bd27815aba6e6fd00bd32df92cc5fa2d0000000000000000000b9293e326442b7700b96a9cda143db740000000000000000024b11780b5d2fd2d400b32a30412641c4e00c7ec9bb612303a500c12123ec34ba28500c73384cbdcad39200bf59088c693bbd300c54353d736a050d00bd3ad013876e65a00c30cb9b71568e1300b9966120c4103ad00bf04ea0f85b67d200b3bfcdd305c773700b36d83da2fb294100a7a0974baf5549b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1074,100020,0xb91e68b661da048000000000000000000000000000000000000b53a8dd49dd6d69000000000000000000000000000000000000ad2d0bbe8b812ac00c16b2c2def79ea200bd138b1ef3396e000bfc22614a5d75bd00bb46189cf62db0100bdd769a22978e1900b9276ce7daec9ad00bb8ad116619a38300b577a899c63cc4600b7930e64284348400af711e8c9e1476600ad1dbbf3b39161c00a336269a4a39f43000000000000000000000000000000000000b92affef2db47ad000000000000000000000000000000000000b54f01207139548000000000000000000000000000000000000ad982773852237100c3e09c0f2a120e100bd1cc0171c8782b00c329dafa818bf3b00bb52024a3e5fcf300c137ece150b900300b9342bd859cc20e00bf053e41732cef500b58d0ee90e119fa00bb0ab1f1bdb425000af992ead5f3802000af7a2162997a3c600a382480864f8fb6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1439,100361,0xbfcfaa7c4131a7500b916c78b6291f4000bf1e4e29fca03a600b74a3daecf4945f00bd2a0e6a2320aae00b52b4a46a61261700b9eb4ae3e25620000b16e79a62e19fd300b5dccb4335251ce00ab29b8ec3ffa64f00ab4467bc7a996a0009f1c4fd3c1de0aa⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨784,134143,0xb36537a0b6e853400b375f85aa5c1a9400b380f9111da055e00af024f98abcf57000af3a26a475312d100af59f7c3be6049b24a3a41558648280400a75859e46b5159500a7dfa58c3144ff600bf54a4675d8a60100b9579d317159fbf00bd3a728ae2faec900b72cd0332f1478300b9e09c6893e9f0c00b38878130bf799400b71f7cd032df5a500af6e285dfac059f00b181a058f20fd9700a919396db1241bf00a5972463239c23a009b498d22f48b9d3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨203,129227,0xaf4288d7f1f690800af512faa0a3d62a0000000000000000000a9f4bc0dd4a0f1700ab345360cd291820000000000000000024a10c78c0900e03300a384d4a2d0c935800bb1414c7690ec9f00b5161583544029e00b908600fa05599e00b1fa2598a94b05600b5a6f658282d9ff00af5b72e5e96a2c800b30ed8a12e485b400ab5b2685b1be0cc00ada29aa9f72f50200a52f3284b1c8db500a19cad155c9096200975d1ec6fb0954a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨253,126263,0xab363d8a947a29b000000000000000000000000000000000000a7100378a5095270000000000000000000000000000000000009d7fab63fed64e400b5db4c0136d9d6100afe1635d1e50d1c00b3d2afa85418c7200adc28dc6b03afb400b181f9fbb859c6d00ab41246432ab95d00af01576e9aa876800a7465c99a08cf8100a9a5eeb3174ba48009ff8648a9539256009da1371c7e24cb2009321ea001ccfd53⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨296,124635,0xb1af983a9faa28400abb4fe427f2b4ac00afad1b4e2aaaaf400a99e521a04e71e300ad66e50ea85721200a7298c164c56bbe00a9dbf5b7a3951ef00a31c175237ad87a00a5709e994b20293009b11c7b6d36242600995c6adb023df81008d33d80a9978fa9⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨204,124932,0xa1e878aa92126f700a1fd8786abe0b2100a305ae0b5617a6c009d676819400b0d6009db7c049faa20ab009de587c363417a62491f4d14b9b30b7c0095aec8627f9cbad00972c245731891ec00ad91b3f4bc3246700a79376b5642bce800ab8cc48e3a0c9c900a57aabbea8b85ac00a945983f817919200a30a642002d59b500a59b2009c3d510e009f014a42bbadb5c00a10d4c90a8b9b6f00976002905a568ca0093e66b7f379d70500898ffecbc0e4f1d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨157,125662,0x9dc172c4a3b10fc009dd4c70fd96a9f000000000000000000009952209d5a28e020099a4897a0bafd7700000000000000000248f551dd2dc12d610091ebea8921e2c6200a96fcc2195d261100a36eb13db4de8b300a7698e365c67e3200a156cafb78bf71800a528adba4470b44009de24c95828f4c900a17ec56e35af0060099dbc69579a23ec009d1baed4f1af5aa00937e2ef237da88800910f08dc6d8cb860085b79ef0458091a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨203,125732,0x99addfced9c05a800000000000000000000000000000000000095694ae81bd12360000000000000000000000000000000000008bf00fa3f8716b900a550c4dbd4dd3b6009f4e6e7cb1367cf00a34b6d050e5f5e6009d397839b599ed200a111ad3288996b10099bca2388660a6c009d67485d1147e8d0095b5a8fdd334bdb00991ac3cbf772d37008f4161a7c5a780b008d157f90b5c12c5008175042cbc24c8b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨236,125732,0xa137b7caad95ba9009b3413bf0a6d833009f32b87b8eb22ac009920b708b9a8fa0009bf9b26e735615a00959747d128ca0fc009947bb873e444a70091775b046774d8d0093ec923f6e77de100896559714eaddf00087d6977c07e831e007b9b3ecda4a7691⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨124,126716,0x914a8b2bb77c949009158f4a7fefc7940091626bce04c910b008bdd16bbd2ded99008d239f3bdc4601c008d41dd6a418c6262481562db11a2461c00851cf4a7c2cde0c00858b9362380b285009d216d6dbf4e73f00971b82102228344009b1993fdf1207ac009505d0ccdea92ff0097c5de3adce4682009168deadfbbabbb009518858f0e80873008d550e535ddadbc008f69a3cc8b9620b0085cf46ae5cd7e32008353f1a95122a8b0079160960a8ce61c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨87,127507,0x8d2f1223bb09616008d3c3672f348964000000000000000000087c31071d5d1ecd00891810269e0c29d00000000000000000247dda21f6f83db310081491d2e46f4c95009906412ecdc84750091fee0a31616ac80095fc06766580bdd008fd6525a538043200939a4c4229b6695008d456851d69d4080091049eb36c8445f00893c9c98d099f85008b7e4d6a72231bf0081fba40442015ee007f80884b1827f68007534494ba9480b7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨141,127343,0x8921f480035f60200000000000000000000000000000000000083e458c50f908b00000000000000000000000000000000000007b5b4ccb47db7480093dbbec18a90875008dceae41b4b25410091ce57d824062f9008bac37b9c0b9abd008f7904d3f96c78f00892bf34f2786503008be988c2f33e14f008524cc207eccfec00877ef1bd41613b6007db11e047f3f8cc007b8a8c587b5fba1007107b55272ff582⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,127058,0x8fb59d32bdb72d10089a8963122b31c5008daa3e0718380ed008789ef1c0f81994008b5c0d3aea6fecf0085136a3bcd353780087bfd7fc80257c7007ffa1a98a15338b0083504074b55a6590077f485104a7e551007747cf0f1d83359006b2ab75627782f6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,127612,0x7fc01366ddab461007fd2bc83837e9b3007fdf30849eec56c007b476f4ba35a575007b8c761c7d22549007bb37bc9e42f0e5006f705788852424b00737c76ff65cc831007506795598a90a1008b9093b63a42f600085834e13cd5ddea0089829d9a2873345008362cf1a7439da5008735bcb55bb65f8007fe76fb6e0839d500837d45f9771e39e007bcc01d0ae78f96007dedcde90cebd0a0075344af6ecee04f006fda444cb033700005f865cec391be98⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,128086,0x7b90d492d08efab007ba213970dcf7ab000000000000000000077269f0967e86b100776ea13e749260400000000000000000006b0f1cd938757e5006f78ff275b4b841008761bf1bb7d013a008154fec6108a49a0085547f155882058007f37f28d0e03f1b0083119a1e2c4a376007badfec65bf055d007f5924902563bfb00779e17c7c6d6fa20079f0b0fda0e13a5007132e7eca4d609700657dda69fce2d0800557c789e66f7338⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,127885,0x7772d75a5d03ec200000000000000000000000000000000000073284a4bcad6354000000000000000000000000000000000000670a72be9706a850083382e62f5abd8f007d2d215fce7413c00812d5a362723b4d007b149d1f98d5856007de779222b33a8800777fb603b216ead007b374f791cf45f500736aee68e4c52560075cf94a73d5ff23006bb641220e8301f0059ba444d5aa871000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,127836,0x7f1490fe904496300790ad231a3400c3007d0abd1d4d340350075e93c37c1a14a30079acc7126bc460500734e74e22cbe2b300770a7bc1cf52375006f1c4dba4117b40007166ece6ee2a9f4006335a94d3784a4d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,129226,0x6dde1c49390e71c006dfd09be7c0090d006f07465137b8e120069069a6d54a521900696778279339391006997288a713e8f800597ea166b635a53005dd3e64b9a7a2ae005f4045626f005890079e2f6da2aeccb60073cfbb1f09ad34b0077ca008dbe8348d00719f87f958077af007561ba6c90c120a006f0d3d97b1c2987007191b7af4e472ef0069b549360768fca006b7d743ac958f94005f734db86d6de160000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,131413,0x697be2d5efba2a20069941a91a8537e70000000000000000000636e90a38b187f300650e4a8a936f4090000000000000000000552036a7936eac20059e27bc2c4032040075926e83349bf8a006f7f8942b5e0f9a00737694fe7da6ffa006d506aedfb4b56600711a448ae851b010069a41d5a06166c3006d3aa34680615a3006543d3452dc431200673e728ee7661d7005b7ee06d49edf710000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,133291,0x652e52c33e3f8680000000000000000000000000000000000005f31bf88bbd16100000000000000000000000000000000000005129325e4cf44f5007142a0f9f3541ac006b31887bd8b3313006f27b3e0400cd6f0069075b40c214cfa006bb493e613417c400653eb3b851de1640067dca4f912b5def005fc32a78178f82f0061ff0503c6946910057206620d2c7ea50000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,135134,0x6bf3ed588725b880065d6830e36742d80069c2dbc857a28d000638dcb0ed78f1eb0067444256c1ab03c005fcd5bbac41cad9006352778ba76a351005b0a5b1f3613128005d662d3f82a6a76004d634ab9872910e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling18 : ℕ := 19190191708161310032936640133012784821907633626845329756995
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 22317666326055057891763400693216377985549574393180989986131
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

#print axioms bound18
end Fast.ShareR32K0N19
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
