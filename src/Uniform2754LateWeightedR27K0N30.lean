import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,30,27⟩
def factors := Factors.ofNum 5432 10352 6137

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d5451ee98c8b94100d5451ee98c8b94100d5451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨649,65538,0xd5bec27bb3fc15a00d5bf80df28682f40000000000000000000d720294679e953900d722bd527ee00cb0000000000000000000d73b1f52e24b58b00d74eef285f119bd00d90461ad6685af700d3fa3603fc64de900d95b8ae33d2e14c00d551f5e7b9518d500d9cf2c10c86b0dc00d5c00295059e52600db336abe3d233c200d724602a147de0d00db8eac56cd2e8a800d75b0f298b2b2bf00db9b1a8b4f41b6000cfa6bfe2e188c060000000000000000000d9183d1586aacc100d918b560dd7a1930000000000000000000d96951f82d0e53c00d96c940d5d541ab0000000000000000000d98a50c63bb93b700d9a359e882e5c5300d766fadb8b4abd400d73db791b6526ea00d7df1afba7d1a6e00d7a81fd05a0563f00d93f1c617921b5100d919075585ff0df00d9a70229015598600d96ea554cae50c400db106152c10cc1900d9b2ac59fe2012d00db053239069fa5100d1c03de970f37e5⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨812,65538,0xd713cc70fbdb4e6000000000000000000000000000000000000d5df8e0a3b642f2000000000000000000000000000000000000d386440d110c82300db16d2dc0857def00d7002320f935c7e00db2da9aea1e5e5500d7132340307d60400db3861d4f55963200d714b721aa034c400db28ef7a68c511b00d5e7cf6c68dd8f400d9b79135a24a36000d3d805c02c0820a00d3be1fb0386e41300cb6f33582345e62000000000000000000000000000000000000d959f89a891bdbc000000000000000000000000000000000000d92c882a0ec08e8000000000000000000000000000000000000d5e5a0afbf9c6ab00d9851b7b66c82d000d941869f12ec59a00d9a59b3578a3d7500d95949f43567b6100d9b55b3995a6e1a00d95b212ccd2f65100d9a0ea92b99a8fa00d931bf79d6fbfef00d9344ec85c615b200d726787aca1ab0b00d327f7dfdf3e6fa00cdbe5ccce4a06d1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨536,69790,0xd982fbef36490ac00d92d377e833646500d961e50034af63000d90dc90d0ca5a7400d92a50692f7d47a00d7ab49918516ff300d7b6f4b0cc4b45600d7108d6f9b070f300d5cb4457570539100d35288ec0da11ed00cf0b357ffe9afaa00c919026da90ea8b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨415,77899,0xd560e56b23f3a3d00d56874c7d1e14b000d56d6bdef7f2f9c00d338c49476e782900d35f4efa36209aa00d37544b74f0bbf83acb3aa1d9d9b434600cf0cf0c9bcdad9d00cf75bc87424274200db9e60a6db864af00d75b740d3dd561000db4f59c006bf0fb00d7124e5afbe521b00d9e880f90601b1600d570cddb3aae06700d92d7ad4597f9d900d3833411df96d3c00d5f90726086119700cfb5df542606eb700cd6d7208b6fb4a800c5141130701ebe200d561e062b4418f800d5696fbf622f36c00d56e66d68840e5800d339f886f14b49f00d36082ecb08462100d37678a9c96f86d3acb47a21aa54a4c200cf0ee3c1cc2761000cf77af7f518efb600db2657bea30a3fe00d75c43937b475b700d9de970af71d2f600d712f867be30d4400d95df57fed2f88600d571c8d2cafbf2200d7b2cd8a03b596c00d384680459fa9b300d56fa7499416f8500cfb7d24c355372b00cbfd41335dfabcd00c5175473659ce00⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨647,83649,0xd3045634606b91300d309dbeef1d62050000000000000000000cfaee7113f7ea2c00cfe1afd517dfa530000000000000000000c7d17a3bb9559d000cb3f6b336f289bc00d971208aadaeb8500d52d41bdf37042000d91597fad43ec6100d3b8801a2bf423200d7746a9c2b49c1b00d30daf4dade971800d5a74bb85a83bac00d101a99edde1cf400d3492ab3bdbb86900cbe85aed93a270c00c9937212b63d5e700c1305ee3469c2e10000000000000000000d305dad6445c69d00d30b6377b1f531a0000000000000000000cfb217a05d55aad00cfe4f91468607fc0000000000000000000c7e1f9fa24fe79a00cb4352652edc84100d9078117164365e00d52ec29f5fd002200d78e5105d50c96800d3bacca5b069bc200d70c2b1b40454f600d30f38d08910f1900d532a40bddf0a2800d1035613cf3760000d1e0767515b59fc00cbeca02eb7cd27600c926785b1d20a1400c1328185aa63216⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨688,87316,0xcf612ee4637609e000000000000000000000000000000000000cd1bf3da4e156c5000000000000000000000000000000000000c5751572ff993b500d717513daa4dc9f00d1c04bab60b53d100d591b6db74c6a1a00d1389294c4237ab00d3fee68a77e8abc00cf677a7d061a10800d3102438ae0b76200cd3924bcae443f300cf7dcaeb92777d800c7b5930ed3a190500c5bc04aff4e156000bd0ea9c4d698795000000000000000000000000000000000000cf646530bd71574000000000000000000000000000000000000cd1f0d21d4cae98000000000000000000000000000000000000c58159b54e2129100d58ffd6e45ab51300d1c3db9678b222500d5212e410751cbf00d13b2b4678eceaa00d3712de14173f1a00cf6ab80febb9b9500d18be0402742f3d00cd3c5ba6404c5ed00cf18309e117219a00c7bc3c3876e39d200c548022e6d16e4800bd1273dad711091⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨753,90197,0xd310b630f799f6b00cf305cce8c1bc4e00d17c71e1221501400cd97ce8e0cdd11800cfcdffebeb86f5d00cbb82774a9c22f000cdcb4849796af0900c9530c61014b54f00cb1776dfc6ff34100c3277d89b67dc5c00c131633d76a8d1400b7739265b360b4e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨634,93217,0xc7bf3821e59bb2b00c7cecb6a05f86d600c7d9062591e0ca900c3ef379ffc984eb00c5278d5c1eefa2000c542dea8e1c553a00bb6605cedc2bc9b00bdf8850d0dbb9d400bf57bb232e0ac4300cfdd30807f0f99200cb74e98bb78b82000cf3e4bf4a5eaa8c00c9dda754e496b4400cd6b337a8b0890600c7dffe4590d3a4f00cb4772bcae659b600c554345b6501cbb00c74608ff1e7738400bf8fb64c7e9e2d800bd551133efec1f100b3dcc88cf47925400c7c305703adcb5000c7d298b85b396fb00c7dcd373e721ccd00c3f5b637b5ca11300c52acca7fb8883300c5461df4be5e34d3abb83bfd0b075e2f00bf0128cad4e1f9900bf5ca1677c0eef200cfdf130eb3a202d00cb776d8d1ae54f000cf41bd6e8c1dc3700c9e0fedc6515b7e00cd714bc5020be6700c7e3cb93e614a7400cb5114493da589200c55773a7419aacc00c75b42ae8c5cbb600bf949c90cca258700bd659fbc23c58c900b3e948dce7fc420⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨582,95814,0xc3db5fde8497bf100c3eba8808c1090c0000000000000000000c10c2c3de2cd89600c14001739811ffc0000000000000000000b90d2f9ec0f224900bb38111f9e2119b00cd0db98615450f700c7a0c552fad647500cb5ddd88777880e00c703153ee69f34c00c9838677da4f44900c3f703571d6b77400c7596868db04a2c00c162a76ca1e9c3a00c37b75534f66ebd00bbced32bd9ddcc300b9a320a9aa3ec7100b11670e8687d4260000000000000000000c3ed139971aea3300c3fd72bd6d2144d0000000000000000000c11aeb02bbd40a000c14f02ddabb70ca000000000000000003ab95ca09352b168000bb53a26c764beef00cfdbb4b3fa834ca00c7ad4139c0c84ba00cf34861b175a83c00c70b310044357af00cd55bbd430c366900c5046e74c97bd4400cb3097d2772356a00c171d3212740e5600c74e9eb6374502700bbeb50e9793944e00bd719a0d9de0dc000b13fd199c908e61⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1289,97087,0xc1013e34f18d6f2000000000000000000000000000000000000bd3ef62705a0dcf000000000000000000000000000000000000b5a29acb6060b9500c92247fe496e13700c3be09f84e941ba00c77420616ea9da100c312324d89d38a500c598b8bfc1d8e4200c10838d6bd8ddc300c36d8bfb20faaf900bd71d153fdecace00bf9ff0f3424deef00b7b2e9f93f272fb00b5bc382c29f2c5100ad071e5756aece6000000000000000000000000000000000000c1139a5fe444a1d000000000000000000000000000000000000bd5f58075fdb8f8000000000000000000000000000000000000b7200675af558e700cbfff5f8fa81a3100c3d766ee42eb55000cb48278deb5648000c322d796e25665700c9686ceb193103200c11abd2cec7af0000c7425a30b45510400bd93231662ebe4900c36ecaba83b839800b7fb699dc874aed00b987ba88f1fdd5500ad70422ffb737c8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1482,97611,0xc90e5e48678000200c10048192726d6000c758aee5ba0e83d00bf3b882bd5d84b400c577a29df860f3500bd3182face1d90f00c34a2967b5ac22900b9a50b8988ebf4f00bf64329ff11490400b3c69796eef816c00b56fbcb473036f200a94b2e08881401f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨869,120412,0xbb332c3901f568600bb3fc7bee951dcf00bb480f7d96a0ab500b714503d8fc5d9c00b748ab625e0f91e00b76680500dfc6293aad8b9f0c473522300b1003cf103053f500b15d8c89b86e68200c583faf1c53786b00bfbbc0a8f86a80300c39101953bc62da00bdb61fe7aed023d00c15ea6728ba0e3c00bb4db3a895dd74200bded1cd7699fb7800b7796e6f04faa3500b9a278ddd4ebb5f00b196a7f222fdfa500af9bdf93de6faa800a58876aa38757d6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,117277,0xb737f16deaf58d100b743db266d258800000000000000000000b32e3293c31860700b36746708ecc0150000000000000000000ab04f9f2974aeca00ad328158a43f8b300c16c0eaebfcf65800bb9cab169f0231400bf824f1f28cf40100b9a31fd14a266ad00bd5dbf006d327ad00b74c2ef4f8cd12500bb03c8c0fd2cd2700b38d69cf51931c200b5f0584b598e3a000adcc16c6878153a00abae0588dcdcd9900a1aa056000be729⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨305,115306,0xb34e3a0d9735881000000000000000000000000000000000000af66ff2a0b20054000000000000000000000000000000000000a784b59b395b16b00bd66609731ba80d00b79684548a72ce100bb8371516225ead00b5a5a74da0ba68c00b967b79f4aec27c00b357dfad7e4cfad00b7131a4cd69d35e00af9f596b3f7d79d00b30f511ab02501e00a9a18c81c3e796e00a7ce6f81bc0bf18009d838ef073e3538⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨328,114374,0xb970b769060d34900b3a0acb311a6eb000b79180bce1091ce00b1b3376d15bcf3000b576514ebddbbd200af62e14bab9513900b31a6ef7e22d28300ab9441a8efa8aeb00af045e3095905af00a520dae3dec070200a3ae2571cc40f18009911d970ac6983b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨275,115078,0xab46f2802be4e1000ab53814c9209b1e00ab5bc0afcfbe06a00a722cf4015873c700a75bf954d4cb98300a77c8ba18fd86b63a9d570be927607b0009fe7d7d41bceb0e00a14d56b29efe0f400b581741c0019f8d00afaf19dfef2b37a00b39f7ef34b970a700adbc3610a8b71cc00b17afaf6e95f78900ab615f2939a21f600af10e9f2df9afbb00a79136d12e33e0800a9bb3c9b571c15500a184100c37fc083009f73591db0881a2009573a758f964b41⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨224,116059,0xa74e0c0996dd69600a75a65f7fc735ed0000000000000000000a3362d19d5f0d9d00a3739f9ac12f705000000000000000000099fc3469b11f236009d2aaaf8befb83700b18aa51d07e69e600abb4e70dc963f7200afa646909d5aa0f00a9bf314ac44553c00ad80203ced97a3300a7630602bb7a11600ab19e59220518c000a39cb5efb1c2db300a7005e81daa052f009dbd89589b0abab009bbd7891568ae320091ae55897d2ad99⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨250,116254,0xa3624ac9a3f90810000000000000000000000000000000000009f6cddaa3d487620000000000000000000000000000000000009786a949444ac4b00ad9363441cc8e5c00a7bbdfd1d6c769b00abafb8fb0b6441200a5c72e0ff14029300a98afea9f3b58e800a36c762343a2e6600a7269307670f5fb009fa8c2f4d0deaae00a317518d43577fd00999ce979a3e18c10097eab08a78345c5008d906e96926e7f7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116303,0xa9a0eb887be538300a3c7f2b2428fa2700a7bdede11920b5300a1d3441a5a2e17000a5971106211fcbe009f741d254ef90f600a32b7544f2e0358009b9b16b4aec8d16009f0d5667511e09b009525a5c8c44b8450093bc354b0ade96c008919fc793f13f08⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117009,0x9b4fc924a5de70f009b5c6453b516965009b64cdfcbadf8db0097265dbf5d045b700975e6f120accfcf00977e214cf19ad60008bfbcfab636082a008fd15422a52c4e300913d6e30bcfdfc900a5a6b366b43ce16009fcc5b2759dccf600a3bf29308387453009dd107806d321cd00a18fbb7d549af0d009b6a60355fd9c40009f197b6f401dcc70097920cb31cee1a70099bf5703cc88c530091733164bb5cd8d008d9e5a9f71f10d7007f26676307e5358⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117691,0x97455919eb44eb2009751bd161e1032000000000000000000009320e0161aa76f000935d880609f2b860000000000000000000878636ea0767601008bd1c756670cf1800a198427ce8bc249009bbaefbdee659ca009fada1b4349af5e0099bd709250dc530009d7f88f87fb578000975a47c1383909e009b12b13e0dfa63000938571f02e764120095dc710a3a33d11008d7589712dbe6bc0083efe5e256e02c000759e5baeff16b02⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117763,0x93430db8ffdf1240000000000000000000000000000000000008f333c3abe174b20000000000000000000000000000000000008380bf82cc7400a009d87ae68897270b0097a8d2789bfe910009b9c448ab4b4ca30095ab9f60e7f9b6f009970dfca0e3ed5000934cda74c174e9f0097096788c0e9491008f6d521e9eb5b9e0091cef7d31088c8900890ee61f5f8d3930079b21575184015700000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118037,0x9976ba79454815000939606ef2d5c3c9009788c08348bf8980091964470fdd80e300955b439112dde24008f3588c93c898a90091e19f05b27d6b0008b3020b30708a80008d71331a440bcee007fbf25b688c2f6f0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119760,0x89d4940b00e259c0089f13386bef5987008b00b42f83a4a4600852030d1ca0a4bc008587cfa8bc6a1150085bad351d3fed9700771441c73f40ba7007b51d21c76d2bac007bce77b465f81d900955df2c10a3fdc0008f78cc59ced7e1f0093670eec1b8373d008d6eac37c7897c400912f1cbe5740012008b0639a7ab8cc59008d7c3507c7e7b720085db0dc8b4753a60087956dcb8f8c43a007d0c1439d2403370000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122385,0x8580f1a20ed604800859809beb9f1a6f00000000000000000007fa21436d31c79d00812eb93e9e293a5000000000000000000071a02d488f145c700775c59a6b8c0175009133c7fda1b035a008b484281ded4299008f34282df9ecc7900893690932f04543008bf7356904ce3c10085a751e823be4f3008932133215d06cd0081685ffd7643eb900835c82f1d3581fb0079146f48510c6490000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124654,0x813ae0a0cbb73950000000000000000000000000000000000007b6a6fd63a1178f0000000000000000000000000000000000006dad260b025195c008d0123d6cb641d500871005d09c7fbc60089f8cad4cb4177d0083f7630508a7ffc008791c077dc8d87600814ae6540732dd00083dd2dcca410c58007d041f9a9218305007f2040d6916a1d60073a071d5b47839a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126643,0x879c2136e16c98a0081b0e7466fb489c00858d4ba0d26b030007f88335d6f053d0008333b58676bf808007bee6fbcf37f1d4007f5df4f7a293c7a0077440ff41dcd5a200799e13d10d87aaa006b0084c66edbe150000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1315245268775676040113179223950155733351414146404050104180030898

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
