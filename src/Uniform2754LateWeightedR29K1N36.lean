import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,36,29⟩
def factors := Factors.ofNum 5217 9570 5878

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d52c8f91c6088d6000000000000000000000000000000000000d72c8f91c6088d6000000000000000000000000000000000000d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨469,65538,0xd74e841ca6b452100d72797b85ba806d00d7be737b94bcea300d78a96fa5ee807d00d9296117873085800d9057c067a7baab00d98a4c941ea1e0b00d955457bee8c51100d9fc47ff7d4a4dc00d99543178f03f5100d9ea9cb44fb258300d1fd670bac492e4⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨344,65538,0xd94296b3198d8a200d944e6e2b0e0cbc00d9466bd0f75d17b00d909cb64e361aaf00d915dbe65218dba00d91cbbb02392fa500d31e88b1e55776200d576684e2d14cd300d5f3dbf3cdd0e9b00dd49d827505da1100d92efda93d6aaf900dd64df75145e65a00d9457b4d8f28c0600dd7198c2a8bbd6100d94774cacd84d7a00dd5f6c1dde1ff3000d9211862fa10e7200dd04d79def053bb00d720517f6fca3bd00d706291a03d56b100cd56107b8d5ae4e00d9438fd017a943a00d945dfffaefc85500d94764edf578d1400d90abb452d5dafc00d916cbc69c14e0700d91dab906d8eff200d3243bb58b50d0900d57941d000117a700d5f6b575a0cd96e00dba988ec854f1fe00d92fd29e4f5aade00dbcd1632bfd669000d946670b8bb1e5500dbde5e524d2e04700d9486de7cba091200dbc829d4a99512500d9220843440cec000db527f6ca52f26900d721be40594892800d541f13c6f0b7c100cd5ce56bce9b473⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨310,69679,0xd7965c2c829dc1300d79a87fd4aeb4b20000000000000000000d5e5a7810e0d91e00d701816ba579e130000000000000000000cfcb390956cc1c600d1eaf559efed6a300dd4af01efcf2feb00d920fe3c0c528d600dd2e4bfc889e90400d9038a07fabe72000dbfded21bf7f55300d79d64719c1729c00db77fb83953a8a500d70b0a7f2eeaba100d98ea1f89da486b00d35f8a79c0ef08e00d1cd005f14c1c1600c9602d1d4a6f95d0000000000000000000d798d36af1e8d0600d79d021d19aabe40000000000000000000d5e8928d2d4aa7400d703008f45fcd320000000000000000000cfcb1f2d96f405500d1ebc91f6a1a27200dbaf5344541518f00d922aaa2ec38af800db8b4ba295c133100d90512d34afc55600db4e7c3eb1abeb400d79fe087c8d746c00d9ef9db7e27739000d70c8fbcd4ef1d200d9078465e31452300d360391ee09912e00d1291fedebe578700c945dd5b0c9e35d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨293,77597,0xd56dbddc586823b000000000000000000000000000000000000d3724a127640c62000000000000000000000000000000000000cd86609bc76522100db96c9201eeadae00d755d31ed91c6a500db4b2b5686317a700d70fb7afaa98caa00d9e7376f65d777b00d571c56d3d5999e00d931c24dffa379500d3892e5c3da414c00d7063cd81427c3e00cf6c443666d02c900cf01d3580e85dd200c5548b7439280fe000000000000000000000000000000000000d5704461dc67f16000000000000000000000000000000000000d373c00c47b5011000000000000000000000000000000000000cd7dc9348e9a27f00db0b0beed55c1a100d7589f98f3924cb00d9b4bba881d35e400d711d7b49ef533100d942770e9df3edf00d574517e3199dfe00d7971fded69676f00d38abe3df28720800d55f16919de97e600cf68760df2adcc100cd5297965069c7500c53bd013729e184⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨454,83560,0xd7e7ad6b461df9300d53020db187373100d770e56005bd21000d3bbed7dda6461a00d5eec69aa99e61b00d30c99fbc09824200d515010d75bcf8800cfe2df67023d22000d18e976cea2793a00cb28d4f9d01641400c94b735e78f3b9400c10028b7d311995⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨505,88378,0xcf397640305211900cf42f7775d087c300cf4935885a1d62c00cb9268d97bfbe5f00cbd6b0d5ed01a7b00cbfd98b178f28e846c376403dc85da2b00c5ffd8ac5abf4ab00c75bcf431eaad7700d7169336c43f05900d1bced0032b719f00d589a3e63986cdc00d12f6bc2e64ddd800d3e3ad4dde8221500cf4d7648d73d5cb00d1e02173b12fc8900cd0b246e4d96b1400cf1bd8b98c3be5800c7940b7d07bdf9d00c58df2df50f128f00bd2683bd447562300cf3c218e03f2a5800cf45a2c530a910300cf4be0d62dbdf6b00cb977af4a6c2fc600cbdbc2f117c8be200cd01556651dcd2846c395122ab82584600c704f2ca7272e1500c760d5b763be13600d7078a1c8e049c800d1c008f7baa868e00d576ac76103835b00d1319a97a740bb600d3cecd5f44371b700cf502196aaddf0a00d1d036cf837e29600cd0dad7be2fa3c800cf1937f6e2a787100c79911f14cd135b00c582979e8dbfae000bd33bc17cb07079⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨579,91929,0xcb72243e235eed700cb7d042d02306a10000000000000000000c7e1799748025fc00c917a47b970a6aa0000000000000000000c118e1ee49874d700c341d75f10b7b2600d368b2cebf3060800cf1b7b723222cdd00d1e9bf26cb8666d00cd72cd46b58035a00d120710e90293d600cb849599c96e92300cf173918066727000c93194d9fdeb31600cb5f4a770a4b60000c3d9c227f82d59800c1d39299900ebb400b94f0244ecaadb40000000000000000000cb78b951b64ab4000cb83a90dbab181f0000000000000000000c7ed304fe59c9a500c91db3e0d4b96c50000000000000000000c134d95fbd14f0500c34ead13df1607300d3562ea1309f9fb00cf1fad5cdd8d96f00d1d38c2b439cb7200cd788ad3df97c7700d114a5f438b0a0b00cb8b453e7061cf100cf0e0664bc964db00c937c544382573100cb588470d6c68a600c3e78a5edc66cdd00c1c9f26813ea11600b95dd38f0d3d95d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨618,93729,0xc7b58c3ce991aa4000000000000000000000000000000000000c52fea484631933000000000000000000000000000000000000bdc2501252f70eb00cfb1e7901d40ca500cb524bcea38feed00cf2141a5fa3bdc300c9b295330bacf2f00cd4f17f436dd9fe00c7bfb3023f5480900cb413c1888c940700c5581815de62f1b00c7936071b452c1800bfc84cdc9f870b900bf05c1e3b46178b00b548ed276b1c1dd000000000000000000000000000000000000c7c1eb581127336000000000000000000000000000000000000c53b0ca84282774000000000000000000000000000000000000bdf0e5f4d80862e00cf9c329066a76e800cb5a52ada9e488400cf148099b16e10500c9bd7634a84ccf800cd41a921a6e3e0800c7cc32f0a270a8000cb369aab7adaff500c563ac189f2fbca00c78a96c0672403200bfe0eee21b3f14100bf017fd954089c900b56039d2144b28d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨831,94711,0xcfa4b2bb585309b00c79bbea57497ff900cf15459f050680f00c705d512258788100cd3bf397d0b1fc700c50982385c0545a00cb25b916aa656e500c18330e8d03d87f00c754aa85f0802c500bb95e9bebe9b76000bda6dc1c22f0d3900b13b547f43f9266⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1154,95725,0xc10acdd7adda42700c114330a678734000c11a5eb4bbc109f00bd34a9cd922d8e100bd6b6a1d972d42400bd8a9c6b55737f446b550b513e3b2edb00b771f192ed6769e00b7ef98cf3f1c9e100c92da18b6c3655c00c3d242bda8099a700c788730edce3d0d00c32327484b26bc500c5b5b4fd12725b800c11e92ebe1a050000c388bb624602b5800bd9e683dc041d5500bfa62457ca5c9ce00b91e3fb675e067100b7407390de7c25700adcb8ca572c934600c10acdd7adda42700c114330a678734000c11a5eb4bbc109f00bd34a9cd922d8e100bd6b6a1d972d42400bd8a9c6b55737f446b550b513e3b2edb00b771f192ed6769e00b7ef98cf3f1c9e100c92da18b6c3655c00c3d242bda8099a700c788730edce3d0d00c32327484b26bc500c5b5b4fd12725b800c11e92ebe1a050000c388bb624602b5800bd9e683dc041d5500bfa62457ca5c9ce00b91e3fb675e067100b7407390de7c25700adcb8ca572c9346⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨491,96541,0xbd26058763d0ded00bd2fc68f6165cc90000000000000000000b9662149b5b2c4300b9a3661deeb9d0d0000000000000000000b1cf73305650c5000b3d589a20fd24e500c54b016cd4638f400bffdcce4e23dd0e00c3ab70fae99be3800bf3c288bc8051e700c1db572cd66ca6500bd36940d2bfb69e00bfb27320a8ab7ee00b9cc48d32e2765c00bd024e9c0c6b7a700b554860314ca98e00b36fcfe994b7c3d00ab01f16ead67a1c0000000000000000000bd26058763d0ded00bd2fc68f6165cc90000000000000000000b9662149b5b2c4300b9a3661deeb9d0d0000000000000000000b1cf73305650c5000b3d589a20fd24e500c54b016cd4638f400bffdcce4e23dd0e00c3ab70fae99be3800bf3c288bc8051e700c1db572cd66ca6500bd36940d2bfb69e00bfb27320a8ab7ee00b9cc48d32e2765c00bd024e9c0c6b7a700b554860314ca98e00b36fcfe994b7c3d00ab01f16ead67a1c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨557,96528,0xb94e7cbef3bea04000000000000000000000000000000000000b5beebd5ae67ebf000000000000000000000000000000000000af645946d27aa6a00c168f0cd60b7eb200bd15f74081beabb00bfd30371b25a24900bb59f61ee65018e00bf0574aa2eb705d00b956fe89519bbef00bbe4f3cc2ea3b2600b5fd20dd41ef6a100b927b4f4a09f61700b14e2cba5ae9d8f00af93cb741df5fb400a5fe89923bf6a80000000000000000000000000000000000000b94e7cbef3bea04000000000000000000000000000000000000b5beebd5ae67ebf000000000000000000000000000000000000af645946d27aa6a00c168f0cd60b7eb200bd15f74081beabb00bfd30371b25a24900bb59f61ee65018e00bf0574aa2eb705d00b956fe89519bbef00bbe4f3cc2ea3b2600b5fd20dd41ef6a100b927b4f4a09f61700b14e2cba5ae9d8f00af93cb741df5fb400a5fe89923bf6a80⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨729,96367,0xbd8be9b9ce3561d00b9311d00b9fe6d000bd0069b99cd4ca600b77c051672a2c8000bb1e94b78e2d21a00b5769a52e47c66600b905d3954d6a4e400b30856982a254c900b52d76905ca5f9700ad100467e6c3c8500ab820a754150c0c00a1a08887b673b60⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨393,115956,0xb358c32a932dbf900b36675096c8a72e00b36f73979fe1a0200af3fa013607d6c500af7c439909f7d0c00af9ed0b05d837cb46a5c563795747c0800a92ad01b5d371ad00a9961026e8f0e7900bd7f2c640f699c600b7c9bf403f25a7a00bb9b45d1dd2841800b5d5d356efaa17300b9767c877cf70bb00b375944ed2d286200b71174aceea9abf00afb4bd7771c91d800b1d9066f842bbf600a9d7b37ae7c902c00a7ea2afbb2dcf87009f03af3593a6dcd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨304,113567,0xaf619c705a57ce300af6ecee03b6db820000000000000000000ab5f5d9bc1b7a4d00aba170d6f5412650000000000000000000a34bfa646ac45ed00a572c4a2ce6e5e700b96e878538321fe00b3b5c379a9dc2ee00b791a3dfad42e7100b1cb3dc106810ea00b577959e351885f00af78074be8b2e1f00b31f1b0661ef78e00abcd978dcdd6e1200af184b5115a0fac00a7120d6d2ad7a7300a51d0f00d6dbebe009b2cba0b0136375⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,112129,0xab7de00cd976171000000000000000000000000000000000000a7a68a01a0acd05000000000000000000000000000000000000a1007bac805b00000b5701772540634c00afb6dc8627d134c00b39930e2b97742900add40fbaea8746100b186abd940faf5a00ab88b04fff2b5f700af32f8c5a0929ab00a7e7da4e1aa76ce00ab3815a7046fdf800a30369154114b9300a13ee447be88e3600971e3cf92b197fe⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨351,111420,0xb17ff1d1ed44fc200abc779a8e6db89b00afad511c7acf14d00a9e8a9c91814e7700ad9b8d3fb00910200a79a63a4d1d0d7c00ab403a73c1fb92200a3e57170449d2ae00a734ae30abaf047009d855551486e83a009d33898e7352a220091c99424060f091⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,112049,0xa3826bd5d3251ce00a390f17b5d49b3000a39a7b2039190fa009f6c04b42d662cb009fb0a9bd85acc87009fd7c69de501214469700147cc50bf7c00995207f8045ef0d0099ca8d4fd3b7efd00ad9717172d53f4500a7ddc6f96ef94e600abc31cf4637c35f00a5fa898b36c9be400a9a8674c952291c00a3a0fa99ffecb0c00a73d8964995f6b8009ff0986ddb5559900a313da289660347009b0a27e8425b05900991c408c8f220a4008f2ac11eb9576f5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨266,112812,0x9f96130c024b124009fa48ce4d2e251b00000000000000000009b933a0f338b0ed009bde339414c092c0000000000000000000938117e7d5327f50095a7b78c7cec85600a9a93b4e8e0632e00a3edeaac1937dba00a7d4c7a6ee116ff00a304c999d69347d00a5b9731a97ca43e009faea7ec5ee278300a35233e360c76cf009d08258fe6806a2009f488a4464495f1009737b5bb164b34d00955598740c3f644008b5f49544d4a4f0⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨288,112807,0x9bbc33cd24b0e5000000000000000000000000000000000000097e84e3ecbcae6f000000000000000000000000000000000000912c1c2d8fa227600a5be8030f38e44d00a101aacabcba67400a3ed45d889e45e3009f1131f5fc94dfd00a1d4578248a7ee2009bc859b8f2d968c009f6d409c146625700991952d3bfb6568009b7045f5180809700932a9d8e1762169009181651e233abbc008751e8239406ff3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112753,0xa1dc61e9c82eb05009d1114173667ae500a10735ce6ecc41a009b219df9e206224009df31daf6a58d300097e1adc42e841c3009b802b7bcd88bd800951a799fc14805200976f72b9ccede43008dc98416aeeba74008d672dbba01cc560083013827a9f85fd⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113377,0x93cf072997b574b0093df588e4ef6f980093ea3c5697996e6008fbc513c71552b8009104af58c2a7cb000911a76f3780954e00874e3302b59fbfd0089aeb3b0f7d8fd0008b1962b8e64c92f009dfa58b31dce3cc00992197a85321851009d155c74bc980e800972f9ef6bfd4b67009b02ab795ab0c8d0093f1727ebb1f7aa0097809eb6e71de1200912826f281892a3009350a58fbc8a619008b4344900471fae0089453da197d9e5e007f69f3e6c0d3bca⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113692,0x8fde963d4406583008fef429c9cdc41b00000000000000000008bdc42def630ae2008d19539393f7dcb00000000000000000008364644a651064a0085e4863b00d5f8a009b01f06b5a762700095263a536a81377009919e20ac8baf1300933418dbb96d96b009707ba5280de2e7008ffabcb00730fc9009391dc2ea31751d008d35b4b9b0a2403008f84b9bcf240a43008766014b79d9da80083eec13d912969d0075746ed0690da47⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113413,0x8bf37cfea34dd29000000000000000000000000000000000000890ad950d02d9ac0000000000000000000000000000000000007f73de03e4440330097025e3cc2d5611009126a9a0f90a88000951b4e7d5ec4383008f3605819c6d72e00930adb781a2e004008d00a3bce6f8996008f9b21812e0b445008935c47c3f59dc5008b909acc04bd98000831f1b46e20085e007b2bdfefb35f882006d4d9d8736d6e07⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113395,0x93039fd74c41d39008d281a8eacc169a00911c3056e70f627008b368b98510c2d2008f09627b10138480087f987e69f6c035008b8bed883c8a106008515ab8d76657320087570b34de0fd1b007bb1af4426b04db00714eaec3d7eaeb300000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114835,0x839b0f9396e36c40083b26f31451c1cb0083bfab229d8b1a6007f27c22bf972df8007f865d4ed365847007fb4f0d7bd1912600730bf07dd489d55007747a65034efad60077c08b2cbf89bed008dffce1af0f532b008922480cd02a920008d12d8a50c7287f008728f42d187e7dd0089ec5d63ddaaa160083c8af9c55927bb0087502d4bd47f125007fd25d8ebf5c71b0081b977bb89c371a00790401f8bc4b2170000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117093,0x7f6bdc7923147d6007f7f7631adca866000000000000000000079f2200117413e8007b515368f65f28700000000000000000006d93a58b97357eb007351dcb23bff49b0089dd314f277fd3a00850c605ebca54e30087f58dfcd4f217300830be8b81e000470085b5013fc2f26af007f8c7240b864f47008324f3fa0e5b6a4007b87af9ceb2f0c4007da5a314a315d1100750c1ca02b98db40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118788,0x7b44cb4f9e8b61400000000000000000000000000000000000075e98e76a1fbe2500000000000000000000000000000000000069a03a52d967e380085a9fb8026406cb007fdc258f97bd3170083b93733571a44f007dd3ed3e2303b7e00817a54f5fee40aa007b530da583aca8b007df75c1a2f0896a007741def0310d95300797fd9ac0ab3eb6006f93e8085e3ed890000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120018,0x817165833767ba7007b9b0705e33e28e007f7a3a344f1b55400798ea7eb50fff2c007d3ed01dd1b943a0077195092891263d00799b335350140770071d767eb19f0dfc00752775650fcd6d00065f1973f68279270000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 48270186740720940947453434694239950759670866370042008620395530

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
