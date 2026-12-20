import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,37,26⟩
def factors := Factors.ofNum 5188 9459 5841

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d529131ed952ed000d529131ed952ed00000000000000000000d729131ed952ed000d729131ed952ed00000000000000000000d929131ed952ed000d929131ed952ed000d17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨452,65538,0xd5c3b4dadf3c2b7000000000000000000000000000000000000d7259e5e6ff5f08000000000000000000000000000000000000d7531b1aec3f9ef00d906cf505a914d100d3fee6353dc08a900d95ec7c98ddb26200d55516c76b02c3d00d9d384ece4bfc1800d5c43690bc724e900db3663a155a5a5700d72741360593c4900db92f54baebf8b500d75f3b1c18592f100dba22adc545fdbb00d10b02147dafac3000000000000000000000000000000000000d9026fd50f3c146000000000000000000000000000000000000d94fcef7eb41685000000000000000000000000000000000000d98322567d89d8e00d74b127f2288dea00d72478fd5a7feab00d7b9daccbd8ac9f00d7866cd3a86fcd200d92652348d0b4f500d902bab7da2e71b00d986431b806cac400d951b29708ab1d700d9f72a36dd856e200d991226ad80d7d200d9e63a07130732b00d303dc2ec7fe2ee⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨691,65538,0xd966da4f9fc399900d928bd7e542138a00d9850cf146ba7a500d93ef1e760d23f300d99427c3bbcb32100d9414532d5b0e7200d982993a15793aa00d91c64f89c9dbe800d9212196770b01300d7194c1ad255d7d00d351305be7ef0be00cf1660d7baaf514⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨451,69644,0xd7876d93dc2adc400d78d1cbe87a8b3100d790d874c3b3f4800d5bd0528a58471100d5e53c3bf08135600d5fc263a45c394500cf5553c50a3ae0e00d1eb89d215ca76300d34cd8c46c9a28d00dd433d4d843b48600d91a1c2369a1f6300dd273e93352984600d7faace7f12e3c800dbf1d75a71bae5d00d7936393819955300db6ee7c71de37c600d7055849d2ef00c00d988b917aa6f55a00d3822391bb8629a00d31d299edc7c60000c94193ec221174000d7882ae636d5ca000d78dda10e253a0c00d79195c71e5ee2300d5be1c209df5a1c00d5e65333e8f266000d5fd3d323e34c4f00cf59fd7ca932a3e00d1eddeade54657c00d34e0332545819800dba06410cdfda7a00d91a944f3c0413c00db7d949e12e40f200d7fb8b18877ad4600db42c05486612a000d79420e5dc4442e00d9de022e38b561000d705e3c5cf2799200d900c9d79c4bd0600d3834dffa3441a600d15b60750a7ab1800c94886d00991e94⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨571,77371,0xd56363111e86ebb00d568ff414b38c9b0000000000000000000d35c7c4e6c456ff00d37bbcd1705bede0000000000000000000cbe80348add34e600cf2b0f8b1345f9100db8b0a09d371a3800d74c0bad00e274200db42d09f81b968700d7093641ad61c7200d9deb1f40d0a1fd00d56cdde7d1f14e300d931d1bee2da71200d3904e4e533c7d100d713534cd0a341e00cfbba353b081c7100cdb9d6ecdf50a4600c5700419ddf0d850000000000000000000d564c9396a9be9d00d56a6799fb40e830000000000000000000d35e1aa72297dd300d37d6658e09ce580000000000000000000cbeef4aeae15dca00cf2d27d06dc782300db00472e213c80500d74d375588d464100d9a49d86385f21800d70a2d992f798ea00d938e6819ae12c700d56e47be4c46f9000d791d7ef812f44a00d391feee58dabef00d56b6f32c0c6ea000cfbdf3dabbaadea00cd22ab1d1fba7e400c550ad561e7d670⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨568,82793,0xd310bbcef79eeff000000000000000000000000000000000000cfe9415cc5b7756000000000000000000000000000000000000c98b204d214ef4500d96e969ee7dadd300d52c5a18484b0a300d916db9573c92fd00d3bcb1fd889dee000d77b5de54cb2a0900d314a5bf760930e00d5b45d3c64de10100d108b5ebe6c348d00d35047117a40ba400cba454e6805682b00c9fbba71fe59dbc00c14b44a57f43567000000000000000000000000000000000000d3124e098e8553e000000000000000000000000000000000000cfec21c42716f18000000000000000000000000000000000000c98b6164cefd3f400d7dde3199e6d97200d52dfd977ec46c700d76d4a1b9c3310400d3bf2b9880eda7f00d5f2c8c8c94fe8800d3163b3b9fd367c00d5209e64124ae6700d10a34ad5f2370300d1bff5300b43da200cba530ec56086f700c95419260a853db00c1372b0d8cb2054⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨641,87012,0xd574f01edd1bf3d00d1cd6a5db97d6b900d50e236e389d96600d141d3c5924d3e200d357aa4f1df5e4e00cf6ec4749b52d7d00d168f0c51ef193600cd2fcf3278d389a00cdd92c2390f938700c732efd4c4c4b8f00c546f67dbd7474f00bbd868bd4840722⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨526,90913,0xcb8ebae69e4615e00cb9bb5627cef64700cba43b7f415fcf100c7d8ce6aec0f98f00c9175d1ae3fb44700c92fd78e67027b248bf9a39afe281df000c30e064c52cf1f600c36d0a00c93511300d38642ccc3c604a00cf341c020022fe600d30b7180c8c977b00cd9678bc10d946b00d13bf67bd819e0200cbaa0a27d7c2dd200cf29ca90469c87c00c93f600580daea000cb407a00ec3496e00c3a730501bd6c8a00c19de41e77e377b00b92bc59dfa3d02300cb922a4c55b5fce00cb9f24c8345f4b700cba7aae4f8cfb6000c7deef34a4edf3e00c91a6d7fc06a72000c932e7f34371a8a48bfb97bff4339e2000c31337defe90d5d00c3723b9374f6c7b00d36eee2874b57aa00cf3645aebe5b13500d1fa2eafe3f12e900cd9967d8953f96100d12cb26c779f96b00cbad798d8f32c4100cf1eb215278e47400c942706a5d4a17700cb3deab9aca7c9000c3ac61e2c7987f200c194b147527038300b9368f52437b544⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨581,93986,0xc7bed6a6db7b7e800c7cd029de07707b0000000000000000000c50ea5a9bc1a58000c53e41f0b7812e40000000000000000000bd36d26f134e78e00bf5861a1313fd1700cfd7c4a051cd52900cb6f6771407a19f00cf389281f6dd90b00c9d3c33d3dee20700cd64632cacc2b2000c7d6e1f7bef160c00cb4a54db3b0954900c55e0b3dc4c840800c7843b39e65ceb500bff67c6cdbcda3400bdf848189e5360700b5665f1da29815f0000000000000000000c7c6d201494e65100c7d5124e524524d0000000000000000000c51554d742c8e9700c5453000dd6a1af0000000000000000000bd52a74decf255d00bf65a0fbb6100d100cfbc9c6050b4a7800cb74d9da8b02d8100cf288dcc3e488d200c9db027f1bd17e200cd53d2a121021c800c7deff83039241100cb3de018e1f4f3c00c56521358666d2900c77c07dd4e4811e00c1025b352671eed00bded55a5e58540d00b57579b6f33fb82⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨634,95477,0xc3fba0338fae0f5000000000000000000000000000000000000c14f4184bdd00fe000000000000000000000000000000000000b9f3d7f5d72230e00cd0c94ebd9339db00c79f96b8d9857ae00cb5ee357d0d0b4600c704fb110c14ccc00c98bba1f29da64800c50425cc44faa9100c76ee453378657800c17f34dd550867200c3b9e274671f5c800bbec6dd3e81d35c00bb1c868b35226f000b16454d9c663b71000000000000000000000000000000000000c50a50702ce8d85000000000000000000000000000000000000c1652be4111065c000000000000000000000000000000000000bb27295e8a6d6b500cfbc698a1fed40200c7b0cd49b00229f00cf224cfe8b166b000c7103f73e35f79f00cd4765c000545b100c510ba455cf588200cb2f8a8e8913f9100c195a370475b45b00c76d95c665c106200bd0dc4dec69c9c500bdd6cb3fe77371d00b1a79cf2d216e92⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1470,96115,0xcbee4ea03c0e1cb00c3ee44be7a94b9b00cb40ad42b46ca5400c33582b6d7ebeb000c9663cea80b489000c133d25bd3acd2a00c745c0d9e19317e00bdb9aa06240e11e00c372c7d75ee765e00b7edc6978c87ce700b9d0030fa39a9f800adad12e2849d128⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨854,114500,0xbf1af1af1485c5f00bf2602c7f1b050e00bf2d477a6aa5dee00bb11e8d51cef56000bb4401a25aef4d800bb608d08008d48048b1e6658f08744d700b517c796bfd2ae500b57894af059bd0500c9280379024ac8600c36a0ad79686c7d00c7423a180d6da1300c1793f2dc789abc00c52a9a954a64b8e00bf323b28a0ad88f00c1bf3cd1815297d00bb72aa0b1c4587d00bd97a763e8c1e5e00b5b3d2eb81c99fd00b3fe7dd6ad4b39200ab0e90cdde1d75b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨296,112144,0xbb29ee191fb568d00bb34b1eaa2eb8240000000000000000000b7362cf9e2b2aa800b76d8db414639420000000000000000000af4803e7baf447e00b15b25fb7bb2c8200c524c2cedc5e11c00bf620dd8531618800c34552a84574b7800bd793a45a213d6200c13605bd5d5409600bb3c36e2535644700bde6e59f09f7dfc00b79287c1cb6a7ea00b9f206a6b43416200b1fd1b9a195844100b11479787081eaa00a723b5af73d7c82⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨325,110639,0xb749e7fc8d3cd75000000000000000000000000000000000000b37c03606b2bd15000000000000000000000000000000000000abf02014db6c53200c12d2d923b76c2c00bb6bc59e663602500bf53cc50ed3982800b98a5f06b794be900bd4ad13469c79c400b752e057a906c8d00bb0ab081b229f4900b3b38d215c5c76e00b71949ce57b451200ade59ced066937e00ad2d677e717a8f800a31549939bc6cb4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨351,109946,0xbd423d38816ee8200b7833d3b22934f400bb6d915a30f4ec200b5a60de1780f7a000b964e6ced1095af00b36a53d9e97d66800b71c062a6530faf00afb9f483188e63c00b319ee1f2c326d100a97656acd2ccfac00a924c4bbb83cd08009dc772e1bd1aa4d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨314,110666,0xaf5c62381047b4d00af69347ba0a4f8000af71a02e135f79a00ab5175543be3bef00ab8ff419be103d700abb38ffb77fac8d48a1ee85b95aa9ebf00a5453e0e0558ca700a5b91f1e6be254a00b95dcebcecb502e00b39fb8f3786a33d00b788d84d727564c00b1bf2ad419f52f600b577c70cbada30900af775cd78a54c9100b31effc3dad750500abca28980e99d9900af011041b1c7ac500a70005314570e1e00a5141d59771fb9c009b285807c41b213⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,111544,0xab74075ccbd266400ab80f9ef233bb370000000000000000000a77b3eb6350c57800a7bffcf7f7543ed00000000000000000009f7575fa430f51500a198c089cfd488800b574f856efeed4700afb674c246bce9f00b3a026e773db73f00add50cb7cd1546300b18db5cc684d5a500ab8a03194f4801800af362d98e44f82900a7ede6860d3635300ab34fa4e970473200a32c674a7252e6a00a14d50e84a3219000975cc8a17d1ba91⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨291,111652,0xa79c72970d7cf0e000000000000000000000000000000000000a3cf6dfe12da68e0000000000000000000000000000000000009d242134f80004f00b18eb02772d5e7e00abd1791b3e03ee200afbd4a5ab5f3c8100a9f3523c4d432d900adac60afa6ce6df00a7a773c3e273fa400ab534838b7f080d00a50a09e0d46f4d100a75cdc395a34e69009f20ea7d63d19d5009d79e11e037e30e009350b61b8afaf89⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111705,0xadaffa81521097700a7f4bc82b38064100abe211cceb5d95100a70c50b6ddffba800a9ce625bbf1bf2400a3c43d02d2c21f900a768a3cf0a11bde00a10dbe6a2508d5900a35e69c14efc9fa0099bec19a649f9b0009961d9a68d20412008f02c16ef025d39⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112423,0x9fb736d300ac8f5009fc688e4ac169c0009fd0c248f1e4337009bab9aa604cf848009bf52f11f286094009d0f63d8207b79400934a02653bd74400095a6685c2a57ff0009713af7e4bf3ee500a9d10bd98323cb000a50cd19eaedf96800a9010130ef8cdb700a31c7dd358f6e9b00a5e45420ad3a0f5009fd7879a8bcf65800a36c5750cd2a75d009d1c75e9e8c3fc5009f43b6d138e1e8200973c952e538de180095430e6ac7fb1eb008b6cb637f92a3f3⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112824,0x9bc93499b2e1b56009bd8f5c5c39ce9b000000000000000000097cd4403f8496de00991002167624ff900000000000000000008f62104d38aa71e0091dcae186368c8900a5de8d275bb5eed00a113c5181a846f900a507944d510135f009f23313d26d64cd00a1f1b4e5178e8e4009be3cd47eb1839c009f7f1ac7c6d716000992b301d18cabe3009b777f9b71f195c00935f86ed0c6d30b008feee2652931253008181f90a726e087⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112616,0x97dfb87afb22a0f00000000000000000000000000000000000095036cd5ab81c3b0000000000000000000000000000000000008b7223017ca67aa00a1e3010c8d96bab009d1636a8c6884d100a10ac238490172d009b26f5d0a20e341009dfab38868a550c0097ecd356dee3a75009b89f0c71ab2d1900952ca815028ed0800978431f0d7473fe008f1aafcb74701c200873375c9052b44e0079607fcb6fe3f18⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112650,0x9de862b1bf47f3600991943ca7760ab1009d0d1ee111a80e900972912b38b3030a0099fa6f88dc459790093e7a4d867ac55600977cf25ce04bc8e00910e9d087f63a4000934d55a71d41e630087afc06d0f41609007d5e78c7b9098b700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114126,0x8f8e2c2d96cc83d008fa4b8142f82cd1008fb17c25d576989008b2147b0be89b4e008b7d7b521c28642008baadfd49c5abb8007f0abec4d7cec360083463075e25b95a0083be8b615812f0b0099e3cfe32216b37009515145eaefcb98009905796d2984e1000931d53ac078f7150095d7b8185e0b4ec008fba2ef19410d0a0093449eb4f1b318d008bc78d1bd7da950008daed54d5e3c0f6008502d94c998958b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116407,0x8b6183c29bbcb72008b747701cf46400000000000000000000085e92afb6af3dd100874ab0e0be26d9200000000000000000007991d8fa93e4d91007f505b30dd501570095c4e5a47fdb188009101293886e7b300093dee49d75a1027008f0250d90bdadbc0091a407a2ccc07cc008b8104fdfca0d7c008f1bad372527cc400877fb9737fc059300899c933772d639600810aeab4d34d9980000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118114,0x873c721b813d78d00000000000000000000000000000000000081e229041214f48000000000000000000000000000000000000759e5f66e224f32009195a2b6eebed21008bc9ba5468b2cfd008fa69ac908bd7a20089c48e67d0ce656008d6cb963d1796db00874a4330b289e400089e8d7d2b67906b00833c5fc78fc506b0085786be34606d0f007b921b2b7dfc8cd0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119345,0x8d60d24d1223bb200878c5178896ae99008b6b5a65191983a008582b3e1b92aff50089343f063ad71a6008312d4c73d7044e0085907814ef34879007dd1020707e19dd00812228fb5484c930071ef5f7d594cdc40000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3218667259185959152796318688819182286320482788498719966235176198

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
