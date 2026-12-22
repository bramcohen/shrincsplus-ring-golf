import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,72,28⟩
def factors := Factors.ofNum 4253 5065 4402

private def p28 : Recipe := ⟨0,65537,0xcf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨33,65538,0xd71318cb7fbbe3a00d713ccec5a63f1500d7144339f4ecf1100d753093fa07eac400d758a8debfecf1000d75bdd2597d68a000d73276919b9c26800d75fd3b6c1e944f00d77872c2f3207aa00d94d1f93c4adf7a00d542f42c01bb18300d9b762b6bf8256400d5a9a0a6063f87000db1f97f6961f95700d71493d355eea3700db7372be00da4a000d75de5aa409deec00dbccf6aa2bd184200d787844774e0a4300dbc026d72f0965000d1da93f2b92861700d70f677983a49bc00d7101b9a5e4ca9800d71091e7f8d5a9400d74e30f9506c29000d753d0986fda6db00d75704df47c406c00d72c372e740771500d75994539a548fd00d772335fcb8bc5900d5c1a716560dfe800d53ec909a84b49200d72898b3a9e1ed800d5a40f3a314e7dc00d7844111405a45c00d710e28159d75ba00d7f51055947fcbb00d7590d63f08b6b800d934ea7347ad71c00d78144e44d4bef000d918a16c314c0ae00d19bf0149189ff6⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨52,65538,0xd756fc4ef3fab1300d758a4a1335e73e0000000000000000000d72629373fc036500d72de4dd25294bf0000000000000000000d3bd3441058e09300d5231da06abe98800db637dd424be8bd00d74567fcf80e06200db7cddc22248dc400d75a2448923f9e100db8770697b6713900d759c6789a539a200db748a3b5ab3a2900d732da447c70f2100db1fd89df14064a00d5522ab4030b63400d73d2addfc2078800cfb1ebb07a63ce70000000000000000000d74badaaaa8229b00d74d5085d81b12e0000000000000000000d7194df4da2ecb000d720f0bf02898a20000000000000000000d382d99a0273fa300d504f9fb2f84f6300d7e5c97799a306f00d73c7674ad1eefc00d9049e36d7031bd00d7500f62db0d1e200d90c4c4e80982c500d74e6ea411d53f400d7fff4fbca1335f00d725d660268d09300d78afde995711c500d533704eed8868300d3a190883daceae00cdb20d560818ee9⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨41,69750,0xd5dee730fbfd8b8000000000000000000000000000000000000d543a8a219d9e35000000000000000000000000000000000000d1c45921dfc02c800db734f13c90ccaa00d7449a65d02d54700db560227d73671600d726912226380f300db26291bf2b814800d5e1ef249abf7d800d9c5fd1b19cbc4600d54deac9e772e7800d911e3f766289d800d31dce77d7d48ec00d501f9cf0e99a8900cbca1d8d238b2d0000000000000000000000000000000000000d5b98dd8fb5089d000000000000000000000000000000000000d51df5d7ec184b6000000000000000000000000000000000000d142a9f4c5e9dc900d9000fd9a194fa900d7332efbd00052800d7d915a329aa30400d71463ef8d12f1d00d797f718f97c9fd00d5bc7de95193b7800d73be69b8da07c600d527db5b566d3ab00d57ce750ac9bc9b00d1b357cf13e8b8e00d155444f82866dc00c9e1dd4f6a3e7c2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨165,76967,0xd7559d90d7144ae00d577aaf2764853900d71f413f2d3188e00d52e8f21bf613b900d5bcaa182d862bc00d3a66fc24893bcd00d53147a12689d9100d1d9ea77b9cdb0f00d33c681305f5f1400cf0ab7adcc0c2e400cd94a24c50ad57800c710ba0480b418e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨401,82238,0xd143c1de439ff4200d14b3b4245bc31700d15023eb4c47aad00cf13e9a269f8ea200cf356b8286eea6900cf488310f736ed300c7be97b70fd7b9800cb07c51d580da2000cb5a55929e1087c00d7b54a3f29766ea00d367172827e648e00d74f46a5d55c1cb00d30c29883a8717100d5cd71dc3e102af00d1537c12c6fbd3900d50e792952a738f00cf54a088c8293fa00d1b9d23ea674e1d00cb8cdd42d05801000cb55e893249b9e000c311c0adc95308b00d1413a109ac991600d148b3749ce5cea00d14d9c1da37148000cf11097c96c90ba00cf328b5cb3bec8100cf45a2eb24070eb00c7acea9c5ab370d00cb0359d6aac48fe00cb55ea4bf0c775800d531180cc14865300d364a1ae404921900d3d60d3d4584be700d30a4dbb81505d600d344ac9e699ec9100d150f4451e2570b00d17f0ddb47f038400cf51c062f4f961200cf3ba2c250db31600cb8871fc230eeec00c7cbc252b36990500c306886aab82227⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨457,85800,0xcde5e401f92645500cdf03a94f6b2b980000000000000000000cb9bfdf0e1db5a400cbc876c2c6ec76d0000000000000000000c5865e47c64eec400c77488687d8dba800d569c4c7718048a00d124417f5f6783e00d509e47b400f79600cfa1d302316187400d35dfbc91e1776c00cdf765b82aedf3a00d18b92c1164c69600cbe5e986b99ac2400cf3ec0a09d3b81c00c901b4a2919944400c78e4a868d0299500bf5c5ba0788a14f0000000000000000000cddd393069a364000cde780c86b6191f0000000000000000000cb91b4583ef2c5b00cbbdf225b50a3cb0000000000000000000c56400937a6287200c761fd1a903fb3600d1fa4c1aa2e150400d12002d9db9ad9600d175f0aa29071a700cf9b6c2ae245b7600cfedcf800e8786a00cdeea1b6dff511400cf188fd817d412300cbdb3f76629119c00cbc6c9067c51d0e00c7f008b5c16c1ea00c5120c040ec40b700bf1f4077a95055a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨486,87869,0xcb5ffb479586ad7000000000000000000000000000000000000c92e209dfd76671000000000000000000000000000000000000c35ba76777befcb00d3123f22625343800cdb71985181ff6500d189dbd7319b43500cd325cb060ea9a800cff8c1b52f5212700cb65dccdffa1a2600cf1439793a33f1b00c9489246d6221ad00cba54a08c31de4b00c52445ecb3176e500c3fa36701eb505400bb84b9ac29137da000000000000000000000000000000000000cb54b995dc78e3f000000000000000000000000000000000000c920a2083e8177e000000000000000000000000000000000000c33023309e03d2300cf806da4d94239200cdac474d4de502a00cf156e710ef1f8000cd2a217c3431f9500cd64b54ba9dacdb00cb5a86a80be39ff00cb8891bc7a9f7db00c93abb84248ade300c92d4490e37a3ba00c50c20a1737b0b400c15e0509efb2a4200bb307eee0920dcd⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨407,89569,0xcd13f740682264300cb2c7b6d06b41c900cb868cfa598fd2f00c9981ca56b7b4c900c9e82536dcf0ff600c7c72784d57264800c900e08e26bbcec00c57c2f9f47663bf00c56985caee8107b00bff3fa59ff42c0b00bdad027bb0a624600b7177a133407c4f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,91588,0xc5079d9d7ce1f6700c50fab32cad53a800c514f52ff2ef25800c15953e0cf1fb4900c18f169bd8bfbe500c1adb86cc77ee078eb9b2a0bdebe3d9a00bbeadd62ddd452700bd42d178d7226a900cbfc24a2c54a4ea00c78fda74c7122fc00cb5af7029bf047400c70766df5438d9300c99ca4b5d12298200c5188fa69f1ad1600c791f34b77e8c0800c1c1288f6c7195d00c3ec4106eb392f900bd722dd567f4c5500bbeb25e44f4158e00b3a901d80bee9f500c50d95506ed9d4e00c515a2e5bccd18f00c51aece2e4e703e00c1644b87a5bb1ec00c19a0e42af5b28800c1b8b0139e1a4ab8eb9f4c4275662f9e00bd00c70a0383bff00bd4e29d16bbc01300cf078fe08ce472b00c7978af6268d0a100cd67ecdca4e370d00c70c865e6b1f05100cbac0e9cdbc272e00c51e87599112afe00c9a0f6f1f99362100c1cc2036430d00100c5fea434bd6282400bd7d862dfc8e5bf00bdfd7e7ea67739d00b3cd132a0d5fef4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨625,93122,0xc1465b239777fef00c14f8635b58b9f10000000000000000000bdc38be69cde8ca00bf018c0764385400000000000000000000b77f35cbd19d87800b9619c425c3e4ad00c940604e875916500c3f4cb77e04f5dc00c7aed1a6694918300c344ddd1dafae7d00c5fa3c657d7252300c155e7c78c50fdc00c3f1607c1bab57800bf16b1d0ceaa54a00c14c22642f3397100b9e730729d503ca00b961fa4c060c58000b11a20b719756ba0000000000000000000c1568d1836e400700c15fdb7e47f60b10000000000000000000bde316e8e9c6eda00bf11c214297a8cd0000000000000000000b7d408b5647d60a00b98c3d04a6cdf3e00cb4c57e776475a300c50488498401c5300c9bee95b3097e3200c352a95d71ec43500c90692a383f8f3b00c1665521b3ba55900c701fa535f39f7100bf272f486621b9200c3588a6d0d36f4600bb09fa59d8b046700bb6f33357d062e100b168083f57c649a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨703,93479,0xbd9ebf333ca9ef1000000000000000000000000000000000000bb385638fb96dec000000000000000000000000000000000000b552665ec10368100c58b7c88c7858a700c1349b47af4d54100c509699fc659c7e00bf9031ea08a7bc400c338ca49137124400bda787d5164a0c500c136d449bf888b800bb5aa271e1ec7af00bda815a9bf4434100b716a72a33889a400b5c63940a952d5a00ad47a18baf0dd52000000000000000000000000000000000000bdc16620c05a412000000000000000000000000000000000000bb5bbb1b91bbb4f000000000000000000000000000000000000b5aff1139b6bafc00c79a425fa37977900c14929221cea8e800c71353a1ce3282600bfacd0f2b57cb7e00c54479576e3b0e300bdca7e1ce6abc0d00c3427097c0c015400bb7f258870d8be900bfb7ecf8e67930500b7498b1494d073c00b7d730c423a5fdc00adc5a763c324541⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨773,93448,0xc3fa8acd6c79e1800bda343e3a59fc9400c353f9cb2882ebd00bd1215e70cc849e00c18ff69c00cde9900bb25bf89a25ca0900bf8933394c968e900b7e1c06385b9c0900bd01a47a87d362c00b376e8b28279f7b00b50fcc5d087073700ab025108e3492f1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨482,98106,0xb78aebab83da34f00b7968e8def95a2400b79e330023b398000b5051508c4742bc00b529cdffc2fbe1e00b53eba8a62b9d7900ad95b2dc2e9065f00af90b68146a7f4d00b1049bc8b70b42b00bfe769b491eeaf400bb4effeb63207ef00bf37b06ff8bf82500b99e1ec6aac8bed00bd5e07e5cae8c1d00b7a367ea075b38500bb4911386e995fa00b54c019c171fc5600b7a08a5aa591b1000b1297bb9c91225000afeaadd4c7417ba00a7881d61808e466⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨330,98984,0xb504bf4df2698af00b50b8878a0f1f040000000000000000000b16c89b4e799cd900b199f736ba11b7c0000000000000000000ab4cd9105e81c8000ad22a32ad5c5c5c00bd4263fbca27d2000b7b4688cce36d4f00bb9961bec4a527300b70c3ab7dcf564000b9cb6c42ebec2b500b51040ef7c8473100b7b733055a45d5600b1b82369fb2955f00b52828a9081814200ad8c632ad0b8c8c00ad5590cffdf09a300a3f85d456cba980⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨386,99140,0xb160d2eef54a7b2000000000000000000000000000000000000af06c19cc1934ce000000000000000000000000000000000000a9237c9978fffda00b9ab5c3299aa46c00b51ec3a28e993ed00b90f48201553a6e00b360d8e56d637fe00b73152702172b5900b167a0ab4e9259900b52519c9bc68e7000af2056190bd8cc800b189901aff92b8300a9cf01980c2e34900a9badbe4c2ee83400a1287d295976a63⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨456,99534,0xb71eb829d01bd7100b17c9a0483858e900b56a22cba8e3c4900afd17e7e47a472400b393c2be2c0ed9800add4135aab201f700b17af5a3f9a7a1500ab664601371016c00ade08137ec38c1000a5edc9ed225191300a708af63646632e009d3e35ed698e915⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨330,100797,0xab166c1d0c590b900ab1eb438e9b21b600ab2424a62fbd9db00a75ed13a9fe66a400a7917ab98fe130400a7ae58910fc2ab88e9ff5213574ac92c00a1fae9c11919c4600a349e26bca05fd700b3805e23b2dca1d00adf60fd85a7aba400b1de11c59bd583100ad2da0da9e7354700b10475e7f09fbda00ab27d94cdd647f100add83fc5d3c193000a7c0a9e52fe450f00ab1b0cc151b4e2a00a378a8b25ec3ff200a34016c200ab7e00099e35df1ec3c82f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨302,101789,0xa76a107c7048be400a773a989e9c01e00000000000000000000a3e487f7ec32d0800a51139d2a9efa2900000000000000000009dacb427e99833c009f756517154cd8500aff4e1975febf9f00ab4339c3dccc3b400af34ff15fe6cb1600a981b37b3cb67f300ad4ff0d7d11820300a77a5704ba0181c00ab35c1efcbd267400a525cceec73b63800a7902267e638ead009ffb67d15c215f2009fc5f0acf670e3800974405c0665d8db⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨359,101951,0xa3e4c18a9657068000000000000000000000000000000000000a15cdf881c4d7c50000000000000000000000000000000000009b7dc29251bb77300ad47230386584cc00a7a2dc1985c048100ab93ab87c3ff3b000a5f497616a38b7b00a9b8c81df9a3fc500a3ee45e240a80da00a799f149898536b00a17f6d0990720ac00a50ab29a3b9032b009d2cce500b4c14b009d2cc4ce167a7150093848bf6ac2136d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102190,0xa9b15ad99aa132900a512c565098537d00a90a8c181824c9f00a3473a29c00740b00a72150e974c304200a14031f13a5ee3300a5088b44bcd722b009ddde1820c0c9cb00a1482d3ff57750500994642f99683fc600996c19933b43293008f87eeae66ded1b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102910,0x9d809fc42f2b433009d8b78ae563d5f5009d92b5daaf9d37c0099e5d812105e434009b1382bc1031a00009b25ef08f34719e009357ca1f89bba8b009567dfa363758c00095c60de3a47ebe200a71ba76e9ed7f4a00a166b2689c648ed00a559ad71fc0f512009fa645ce21c7a9e00a371a3f07558ed6009d978115670053500a1499a9ec0d88be009b3183001ba67fd009d887c29a2be04e009700e4da410eb5c0095a67b903fc0f44008d2af1b96a9ae7e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103180,0x99f72059266f94f009b01f6c67633d65000000000000000000097538b13c18153000977c46cb76d994a0000000000000000000912f6f691c2a14e00930c783f7fbae5800a369b82991e956b009dc8ea1cf5ce81100a1b89a7261ad814009d0d3e65d4fb197009fda3150d35fa79009b0658f17ce8f2e009db20b7219a0b0f009796eb1b41f72fe009b1884344648931009363c856c7d602100932f5b1a05baedf00899b3af98bd41e0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102643,0x97448b5e40164d700000000000000000000000000000000000093cf22641bd54250000000000000000000000000000000000008db7fd748d3c77a009fc20dbaec332e9009b1c66775c2a9c4009f136b2222eb7f30099513354d57cf68009d2a9c03b9870f900974ad7debebc32b009b13bb1d39c49380093fd1e0d51e87950097626af41366d3d008f7f284224d568f008f13dd268230d410081e10cc8569c9ec⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102610,0x9d0ef8b62dba6d20097561efb59d5734009b4aedd8c2b913c00959428e001ca2550099633ffe53c7c200093853cf2ad96c8600973e3e072aab646009116d2b027bb65f009371a985759bf23008b161cdbca0e19d008753e314613a45b007b6850cad6e626f⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,103968,0x8f821886ca35d64008f9417aa7b78262008f9e483e448c325008b859d765568638008be49d27b31677e008d09b1191149123008170cdd87093b970085aa84c3a10a1ab008722c93a7fa0ab700993e78ddd153ac700938fe00f8d4ee2d00977d64119a17de00091cce4ad877a221009589b71f141fdbb008fa539acc4cd90b0093478a9b854b164008d187717d51b890008f422030981fcd40087509e8e8d4f577007f503581e792cab00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,105993,0x8b99e343076efc7008baacbb85e4faec000000000000000000087a084c54ea09d5008900726c2b2acc200000000000000000007d15cc82da1f6500081b7d00add11e87009560aedaaf0555c008fb745b5c94ec1500939d9bef3904567008deec8a4fdd2e290091a09011fc5c0ae008bb607f6b27afea008f55bb6a9ef560300891e2fbfab96b79008b63f844a25179e00835ba0c79a909b80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107331,0x87b30dfe2a2d85000000000000000000000000000000000000083d94b94f8ce17a000000000000000000000000000000000000791e751fe0fcef00091767078a0115ec008bcfe83b0b2a7cb008fb1a6a892097e8008b01e0370643baf008daeebeaa1985860087c11000e18faf8008b5d72a8228879d00851a8e1638e49fb0087684cecf8c8382007f06e499d8044d10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108457,0x8d82510d51d47ef0087dc80d94410ed1008bb9b861e053e64008704e50d1d218b80089ad4e1dcc9c5260083b774fff05682000874bd3436143a2a007fe93d48d00bb8d0083286c1da29591700755674111bbefa30000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4831798087960754943997626236250255650006528383321123783223341733

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
