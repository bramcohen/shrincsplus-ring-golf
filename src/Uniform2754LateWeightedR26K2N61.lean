import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,61,26⟩
def factors := Factors.ofNum 4277 5216 4447

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d347a21e6545d4f00d347a21e6545d4f0000000000000000000d547a21e6545d4f00d547a21e6545d4f0000000000000000000d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨54,65538,0xd5d1376a9e1c04a000000000000000000000000000000000000d72f06550877bfe000000000000000000000000000000000000d761558a203efd300d90e90a91f0f88000d506ee5809718fe00d969234bcf0016500d55f1711b6881a800d9e180052788e4500d5d1b9207b5227d00db401a7b0576f0300d730a92c9e1594000dba193c05a15b7e00d76d758b4c588d500dbbc8ba3a579f7100d1da74f386fa762000000000000000000000000000000000000d723cba4569597e000000000000000000000000000000000000d77be48c52df493000000000000000000000000000000000000d7b9d39615748a900d577e7480a88ee500d54a0767723511f00d5f5b1e0e90d57500d5b894a75ed4f0900d74e4ebd613ef7a00d7241e3b226f10400d7bbe6cba3356ef00d77df9eadb6645400d91f9da812631c200d7c94457939d18200d91e7184f4f645100d3020dce20b6749⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨153,65538,0xd7a0218abe7d42c00d7577c44760ee6c00d7c4b2cc809624600d772b5441e6bf3e00d7d96c9c65969a300d778957d8f46b5b00d7cb77cdc2cce9e00d75435d49fc1d9a00d76751fa1bd8f8200d574651782a734f00d3637bc878a300600cf706cc075f7793⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69037,0xd5ec7b48958e44200d5f324fd193208a00d5f7853f3c1078f00d529df9ee9b43ed00d541ed6cd994b1500d54fa20ee35404700cf60e01582f8a3300d184d517406c76600d1f81c1fdd5e8e600db86335dcf009c400d75572b78dbd66200db687c83ecf8e6500d736a589c0b638000db35a23c6507a7b00d5fa8078b55f4c500d9d7db4d16498f600d5585482c51140000d9106c12859221400d31f548fb3ac95100d3631ffb5496a4000c9708066999912a00d5e9784a31b0f7700d5f021feb554bbf00d5f48240d8332c500d5279880db5831300d53fa64ecb38a3b00d54d5af0d4f7f6d00cf56558f62ad20100d17f8fd43046b4c00d1f2d6dccd38ccc00d91502e234e866200d7538d7c724525b00d900ae31478196600d734e4f4b889c0200d7ba2ba5f02bfc600d5f77d7a5181ffa00d75239a8c65658100d5560d64b6b532600d587022d01e203600d31cb1ee2b99b4400cfd70defabddd0b00c95a3b8802e834c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨612,76263,0xd3e5f1a601248ce00d3ece8be32d1d520000000000000000000d1fecda2b3d2e1600d3135d66db411bd0000000000000000000cbfe9b34402940f00cdfd40295f50b8f00d9fc72d69eb007100d5ad8644bef064000d9a6ee934a98d8f00d55dfe1f35b3d7000d941e776e8bada700d3f1b5d61a83f2e00d7ac0a3f6dc1ed300d320793b870a06600d59d816b0ec7c6700cf644e9481c108400cdee54b30e4c9cc00c5b4c6665484fb70000000000000000000d3df21e2eb3142a00d3e61010fa8ad7d0000000000000000000d1f53a21b50a7f900d30e7c46831e0790000000000000000000cbd7a2a89a068c100cde8244b11db6ff00d76b68b11cf8de500d5a875afaa4f58100d72f7292af0a7a900d559a92be28368600d5cf45f16acdfa000d3ead71614c120900d5355cbd98a2d3e00d31b89460c76f9900d32bba3bb79c2d500cf594178d085ba300cb59b995a3ea9a000c5620510f0ad219⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨487,81482,0xd192a9df1263f42000000000000000000000000000000000000cf813f71d2b5618000000000000000000000000000000000000c9aa43941a0a11a00d7fb954ea5767ea00d3a26fc66bdc6c300d789c91d1dd2a4600d33c9f64fb5123800d7135d1d17853eb00d197dfff7b2ab9c00d54981f310e7edc00cf9c92d22da33f300d3105aad370238b00cb7c74fc1e87c2500cb29c4a680d2b2c00c1b15685928f40a000000000000000000000000000000000000d18845018729f8f000000000000000000000000000000000000cf737f8d84802f3000000000000000000000000000000000000c979bbae9bf741800d56c705d62aa16100d39a03cc438adcd00d51c0209994269100d335b0fcd7e2df700d38e8ad002502d000d18d6ba025ad33c00d1df8a73651df0a00cf8e83ca1da459000cf8e7e1e0d2f89200cb61706a875aa1d00c7a4a6adbc8d46f00c15c29f41c821ab⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨436,85713,0xd331cf2d4710a1c00d14c4cb8eb283fd00d1c3e9658d3a7a500cfd872e10e6dfab00d127e2aff94ce2500cf1587ebfff7eb100cf44a68b634e55900cbe4da39fa1785b00cbd10d2e4a5289200c72b86d465a080d00c3d9308e9a29dd900bd1fa5c259bde8e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨301,89547,0xcb44e9af84ba78700cb4ebbca9f7afd700cb552efbfcd2fd600c7a3d90ddeb6b2700c7e868b556cdc2f00c907bcb362c8a6e78bfd57699bcd8b2300c3183738e2acffd00c374efb26891b8300d329a67a4a6aac200cdd8ba565a5aae800d19f4b7a5b3899500cd3e3ad8abcc4cc00cff803970d5571f00cb5993ee524b3f800cdf0150452bbc3b00c91421bdc888b1300cb27d1f62e2156000c3adae9df1f585800c1fbf27e250b54f00b9a149fb59bffd900cb45b65fe7969d900cb4f887b025722800cb55fbac5faf22800c7a55512c7e6dfd00c7e9e4ba3ffdf0600c9087ab5d760bda78bfde60f32b88d0100c319ada5ed38a4100c376661f731d5c900d18016fcc4609b100cdd9b5f5d516f7700d10d9769476e0d300cd3ee6baddb716d00cf48e397677dc8600cb5a609eb52764b00cd470f3867cb5d300c914dfc03d20c7d00c98f5c5fbfa22b000c3af250afc8129d00c1532374048913100b9a57ee4f9f3781⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨413,92393,0xc7895bebd58349f00c7949e8096352750000000000000000000c5071d23ba95a1b00c52ecfadf8c7a910000000000000000000bd8c177b311940b00bf812d54f70eafd00cf805456d02365300cb2d56a7f6f21bd00cf03ed4bbf8f7ac00c988dbd05ae22a700cd31df670f43a7c00c79c747d781cdab00cb29cb7090f6a9a00c5494215ac0e55b00c78080be71a3af900c10f4eaffbeac3e00bf60cae4ac9e2b200b714d8c8ec894c00000000000000000000c78b0caec853f6d00c79653ff4a513310000000000000000000c5084670d09c6b300c5300836bf2f08b0000000000000000000bd8a2fbb63a205400bf82405ac38762b00cdf109e145e4fc200cb2e99cd407e75600cd523fc0ebe0fe300c98a7f094ac99b200cb8fd5e6887101600c79e2d35bbbca8200c98862f533acbd800c54a84490cc5e7500c700a64940132b100c10ffb7d765368800bdda767756ec75700b7077fa0539d69c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨461,93617,0xc3e36d0c325758c000000000000000000000000000000000000c15e763870c3b46000000000000000000000000000000000000bb51ebeff7c9e2100cbd67f2845a643100c76ee66392ae9b800cb3a9e82ab9cbf300c5d95e61ee6251800c96f76c74fdc39600c3ee18a5c7559ae00c76694fa18a0ab600c1885914c96c46100c3d72b3d29bbf1400bd253206dff6a0d00bbb1ff3a773e5be00b33cda98e25dece000000000000000000000000000000000000c3ef9062fd11fb3000000000000000000000000000000000000c168ecc3cd993ee000000000000000000000000000000000000bb645d775b87c4c00cf0b69456395ff100c7776beb27b198700cd65a22e89132d700c5e45e1554b4b9800cba1b4048fc755100c3fa44af5d7928800c9979b5849fea2d00c192e9afd8ace6b00c70bcb13433851a00bd2f7888ebed93400bded551f758be2800b336835d62d3981⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨973,94072,0xcb418b2c36c985a00c3cba305f23dc6a00c9abd61d1ec055600c3276100da9ca1200c7efff78a01e4e000c132a06bfa369d200c5dc14dd4be202600bdd8ab6c21c4f4f00c32a2311f74948b00b9365b207ef366b00bb12f3fa23fe93900af6f35d5e92ba56⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨590,99845,0xbd82f6ebf2ea15600bd8f5158384428200bd976e5562c37d000b9d6779dd8e3d0900bb0fabf121d93bd00bb246efc363309100b33cb57c4ddeba000b542469839fd4ed00b5a69813ff172f500c7018dc9046c70800c1609143547a0e500c5427a13bd7245900bfa93f0d4a2a8dc00c35e9e058d05da100bd9cf55f478cefa00c139ad25784503c00bb319bb8989395b00bd69783f6f6f35a00b5e3fd5c179d0a800b56c514bf82b52e00ad103643f39ad4c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨315,100971,0xb9db4a6ed4b3dd900b9e8f3af4230e950000000000000000000b732e0b610ec3f300b75e0b20d56c6bc0000000000000000000afec257f3feefa200b1bf30dd345a92800c33ec1ce15cc34200bdac2d239f245f200c18b6de03fc7b6600bd0046fbc5b958b00bfad13150231ba600b9f2774d0dfd95600bd87572a6dce29600b77ac53084a2fba00b9ea2a0f2f798fd00b3369094a5b965c00b1e0fd0821a95a000a948de9e947d690⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨372,101125,0xb72d66892af30ca000000000000000000000000000000000000b3a4b5212efe89c000000000000000000000000000000000000ad9ba985e0e833900bf8916c2d41632800bb05d8a12037bf600bde7d977ee4001100b93a19cab74e41800bd0a13e7404ece200b733dba5e30209f00b9ea5092e2b839f00b3d34f6731cc1c600b735eb80473684500af567b971a19bb800af2114f40c00ce800a56cba7f320aab9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨450,101341,0xbbec3b3aabdced700b744ad5c64b89b400bb308f66e3130af00b5842810a2a90b200b94a353eb4f29ba00b378d148896cb0c00b72a966d0fc532500b11144466d260ee00b364fbbf88a167e00ab5031042ebf4d500ab453afdaaf8b8000a167626a2381a28⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨306,102460,0xafa478012d68b5f00afb1cd87dc0139800afba8f6fdfd7b7b00abf1ff9bd4e09be00ad1fa40e7025f8c00ad35a886d2c43b278a537a5a3d3a6a4500a7470e0f9a3454200a7af2018a00ee0900b9358409427db5c00b39219eefa196c600b779c2c33a3637400b1d8f9546915ff300b590c0ae81c1cfd00afc086d52fe85f500b35dd52c20c3ba700ad43a13a8311da700af87dd47ef7417e00a7eed13e559862700a77ca21ce5d5026009f0733f019b4793⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨282,103366,0xad01e7a7c77c31900ad094f59965a77d0000000000000000000a9446460e67f6c100a97221a01abc70c0000000000000000000a300e10fd024c1800a3cab984cfb324700b57b2d3102001e000afe73249968eb4200b3cb85eb354173100af1cdaa6959cdc900b1e6f665edea9df00ad0e77752ea824d00afb14cc7cb98b8300a990926e3bc503a00ad07f2ea4aff32200a53ee61bf8f7a8500a500e31ce75a7db009b52b49edfa9194⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨346,103459,0xa946b4a9d9d06f5000000000000000000000000000000000000a5bd2415fbd276e0000000000000000000000000000000000009fb199f0d1024e300b1d2356a34688b000ad295dee19287b400b11ac30bcb9cbfb00ab5c9975defced800af2d594fc368f4200a94db5e8cd9cdba00ad0f1fe4203143b00a5ee7b76d746d1100a94e987f7fc2b4c00a162e1a8ad97dd200a1396b1139f707000977d707aa175886⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103618,0xaf231cf0b355ccb00a9700ca17d4b05300ad6059824e1d37f00a7ae57e5f4f13ef00ab75a301a0f290c00a5989b66ad36b5100a94a90ef042fb6000a32227b46dae38f00a583b3985d4e07a009d63f6a40279499009d643760605b528009361dbfbdaff437⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104321,0xa1cdaf828e530a800a1db872efd3660b00a1e4c40d9a72cfe009f135e3d41c37b2009f3af11e46c40a0009f515050424bf4a00974f515371ddd75009974c02a704989c0099db8156564117300ab67e6ec2618d6e00a5c5c700fdf6c9e00a9af8ec46a05d4d00a5063544d479a8500a7c29e8ef5021e100a1eae224d325f8300a58411d525b654f009f5f5f93c7f082200a1b1ad2b1dcfe6a009b0e56a2bc196f00099812dc50885bca009105a49f10b37de⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104597,0x9f1d6e8bfe65acd009f25462fdedcbc600000000000000000009b6baaaa893e6c7009b9ba2603257c41000000000000000000095198157a65ea310097094b70fc6f07100a7b18732e594ac900a311003eb59502500a703cdf67e36f6100a13bde8dedc0d3b00a5111b9ac540023009f2aa6f86954a2200a1e39c7f1179a36009bbb0bcd8e47b3f009f27d533a59cc52009766c178585e94d009709c8a28aef948008d59c6b4a99a12a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104037,0x9b5f330995aec3000000000000000000000000000000000000097dc9e7fea0383b000000000000000000000000000000000000918a0f84852949f00a500206870e630d009f42c8aa87a258900a3349a47124793f009d77f85c969b1d200a14733c338cec4f009b66944fefb179b009f2507b7b6a642f0099088475a8f838f009b66e4eb91ebed300936f429c3a582570091c653a4c0da403008545cc10673c457⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103912,0xa1275a2536cabaf009b73f9d9be7b48f009f637aa47ceb3340099b03d8384ba826009d75d3d2d50315f0097958652ff59770009b45656bb8d44260095164bc0ad8cc2d0097683fbfe64c40d008de9a2a6928321b0089ce22b6f9137a0007da9f15676c4c34⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105181,0x9382435b9d3202d00939503454d7d6cf00939fa0ff3753373008f7228c56e1da1b008fd0fa7d5cb2d28008fffa8e57c0cb7400853d59adcf9f55c008975a1a2d3f34810089fe1f494620898009d4d98b29e2af960097a1fd0756a8d69009b8a304b97c27c10095da704ba75d11900998f0e30562e3de0093a6dcccea8f946009742824d1bb23f600910e934b392a76200932af36ddf4ba46008b2768486a4c81700818c11585c2ff5400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107136,0x8f8c61da6dec37d008f9d94992b010c300000000000000000008b7dd84cc5cc72a008bdc79051a484fd00000000000000000007fde155a8f97c8c00858146ea9ede584009964442bb8321f30093baf157c090d1000979ca2e79f555b00091ebca99f6f3313009597fb232bb97ef008fa90066c2069bd009345cbd2a0a894b008d0b6cde31f1e63008f43b1f73b97885008730eb713bde19f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108411,0x8b98c7bff69c4c400000000000000000000000000000000000087a9eec426917400000000000000000000000000000000000007becfc13f83c32600956db1d53c8fb31008fc46206171c1d40093a2a5959058095008df0445fea2a5430091990beab5feb19008ba6a9ca4967ed3008f4423201563ee800890153327751d15008b435018ef65a340081cc96ff1070b3c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109412,0x916df538d10ca9f008bc2eead4088f4a008f9e4d66b57bda50089e833084ef96a5008d8d0c0b3f24fa6008793af935984faa008b2d6b78ca716b00083b48e4f65e6724008707d4685751113007926ad09f9ac3c60000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 12369370694292239969524731642092137821255984733579006477116457951

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
