import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR35K0N25

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,25,35⟩
def factors := Factors.ofNum 5385 10242 6088

private def p35 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d541aa80e28b7af00d541aa80e28b7af00d541aa80e28b7af00d741aa80e28b7af00d741aa80e28b7af00d741aa80e28b7af00d941aa80e28b7af00d941aa80e28b7af00d941aa80e28b7af00d19215211b2e59b00d141aa80e28b7af00d39215211b2e59b00d341aa80e28b7af00d59215211b2e59b00d541aa80e28b7af00d79215211b2e59b00d741aa80e28b7af00d99215211b2e59b00d941aa80e28b7af00db9215211b2e59b00d9014856b0e6bd3⟩
private def g35 := p35.grid factors row 35 Table.last
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) (Suffix.last factors row) ck35

private def p34 : Recipe := ⟨730,65538,0xd5bbdb7648b0c3500d5bc7b62c861f800000000000000000000d71e8ac1585220300d720dd59ab563190000000000000000000d737c32c63bac3a00d74c03112bb364400d9028a76151177600d3f6a462e4222f400d95915b9b4fc08c00d54f9374a2d784e00d9cbe7b8211042400d5bcebd28ef412c00db31392801d943100d72260284a2a37500db8b8fbc23a783b00d75834a8d540c5200db96116fed2dc5700cf572fd56d0f4030000000000000000000d913d07d27b48c100d9143475f6e74a70000000000000000000d963f259a80461800d966d9bd394ea780000000000000000000d98293f847d425400d99be51a40176da00d760a78c07aa6a500d738864cde0978500d7d6a991740db8800d7a13048e759be100d9397f37bcb553a00d9147abf5680cfc00d99f898728ca1b400d968bd57acc19bd00db0b5ff13bcef0e00d9ab23daed82bf800d9fdf9314ffdbc800d165ee8771f07d4⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨884,65538,0xd70f4c77689ffab000000000000000000000000000000000000d5d688efe0a9ac1000000000000000000000000000000000000d3719a840ec861900db12a54cb63170c00d5f88c8f510244e00db28f5db13eb6a000d70ecada4f2356600db332ecbad7f02e00d71016738334c1f00db23386f2a5aa8a00d5de1b43cb0000900d9ab013d0b756b300d3c3a27a01d173100d361a25b6f0c21900cb0b25ab8e7fb57000000000000000000000000000000000000d95125fe929165e000000000000000000000000000000000000d924276e70f576d000000000000000000000000000000000000d5c8075c4533df500d97b3690e0af1bc00d939b655f08d34300d99aa4849753e2100d950a6fabc8142500d9a98f1cf5008d200d9522286538d08300d994a60fba685d200d928e31f760abe500d9286eb069e306300d7174b381a2f32e00d1cfbecbe49003000cd422365913da4b⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨513,69896,0xd9753b43df855b800d92292b0a372fd100d95490f9ff9dc7300d90390eed3ea74b00d91e1bfe816c28e00d79992cd6e0e57d00d7a20acce6d9c4300d702b098d2906da00d5aca38937856d300d331f8885e476dc00cd81a8f04406abd00c78706f9f7eb0c3⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨493,78138,0xd54a070744d82d700d55146281c03c5c00d556088d47895b200d31d2abeecaa4d000d341bf50bb6813c00d356971e8cd983230c9e45704d28799200cdd3890b2b5d5f800cf487bac7bcb00500db89c5075c55b6b00d749c8d1c1ee43600db3d6254208693b00d70322e7536da0400d9cb3932afe268500d55946a2e8707c500d917f406871317b00d363d1077a1f8b700d5c7e59508c0f4900cf827321ef2eaff00cd0406946d55f5100c38ececdeb371ed00d54abc9b56453b900d551fbbc2d70d3e00d556be2158f669400d31e083942a3a7300d3429ccb11616e000d3577498e2d2dd530c9f696e1308f89c00cdd6433d5e4685700cf49d8c5953f93400db14caf51313db600d74a5e049b5ef0600d9c048abe837b1c00d7039dc627818a200d945a52af346a9900d559fc36f9dd8a800d78fcd559e52d6000d364ae81d018e5b00d5490633743074800cf83d03b08a342f00cb66ddd5d15153a00c3925e12abc2a84⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨720,84062,0xd1d9b7cfe8d98ec00d1e41d4772cac4e0000000000000000000cf7d86b8d1b82a600cfacca423d1c9740000000000000000000c75a4c9611e99a800cb0c03ab1dfe97600d95761d2076099000d517b20d41456fd00d900a96cff44ef300d39621e49c6e94f00d7552ab204384e000d1eb5196538d99900d57e562b7de967300cfcc1f639c1f58d00d321de12a54cae200cba2f2649be99ad00c921931ea87b25200bfad11aa691491d0000000000000000000d1dbdff8802ada300d1e649a2fae9b0c0000000000000000000cf7fc6624cc561e00cfaf1bad408d3890000000000000000000c765c143f3e4ed000cb0eb7fa566e59e00d7e536b415e7ed900d518c3d973221cd00d76c8c2b267d0e500d397c4f94f9bfce00d5e66b1d630c5d500d1ed80ce353cc0700d51245b6c21a1fe00cfce7c130e2dfa100d1a3477ac2577d500cba5e882b4b871700c79fa332bd9a2cb00bfafd5c2d0e8bed⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨765,87831,0xcf38eb214567ca2000000000000000000000000000000000000cbea04e949f14ac000000000000000000000000000000000000c50f94988fc8f2700d5fb040547c5af400d195e5230936be600d56a0ce54fbc04900d118c80308569be00d3c7d1646d4088f00cf3eb710c0d4d4800d1de85a34da7b0600cd0fae4b49fa80e00cf46dfb9b1b73cd00c764d30877caec000c53602e119c8cff00bb6b09dc8e3c091000000000000000000000000000000000000cf3b29242c8335e000000000000000000000000000000000000cbee518877583a8000000000000000000000000000000000000c5180424775251200d567531a85ba14900d19864074cabee000d50200cccf6824300d11a9972fb1138700d3461892bc3990d00cf40fa42a85a99100d158a88ee028df600cd11e99f318b5df00cddb731073c4ad700c76966e9e38ad5d00c3c223096565bfd00bb6f8ad26e62fb9⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨835,90772,0xd1dd86c7367d08700cf0bd9d88b1033400d14a9f213f5a04e00cd63cb326c1321100cf8d11f4b74e95c00cb7a4c0fa3a060f00cd84095bd93612200c91afe16511f98f00c9c7557af12a60b00c1a5624863c8c4a00bf8f4d1d3a2bd9a00b5a808aa0582b20⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨707,93913,0xc77232f0e72d0b200c77f95dede58e1300c788609473d016900c3841232c041ba800c3d41ada24f3ed800c500da80f88e06b00b9c594e9a7ca96500bd5c433210139ae00bddeb47193dd4f400cf999540ff4cfc500cb3f11fdf05fdd800cf0eb7b19fc053a00c9945b488ce15fc00cd307090fbb47fe00c78e5df91b44c7100cb0b906175d164600c50f528106e660c00c5f01f06df186f500bf1744b1d88da9500bb96f11e9f5209e00b31141c33ade8b500c774ba70e96f56c00c7821d5ee09b2cd00c78ae814761262300c3884a5588bf16200c3d852fced7149000c502f6925cccb4730b9e857d6c756f1e00bd61de987ec0fd300bde44fd8028ab1900cf984a53e7db86a00cb40c2023b83c5800cf0fc506f05582400c99698b812ea30100cd3384f901ab76600c790e5791d8712b00cb11e155674b72300c5116e926b250e800c7083c0f604da3800bf1a12650fe45a700bba9580d5442bfd00b3170b152cac38b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨641,96725,0xc37904bbbed81f400c386afa3bebda2b0000000000000000000bf8c91c6cd3879b00bfe111e17d29a1c0000000000000000000b747c42d58c0f2800b9a1517b5aaae0100cbc065417c50d3d00c7590417e542c5a00cb1f6e0854b35b900c5a7151f503bc2b00c9386cca092bbd300c39038d024d16a900c70dd22bb70c53700c10ccfdbf96023600c314bfe585b155400bb3b126dd4e80ab00b7e5dd9faec5bc300af375deeaadce650000000000000000000c3846458570cc0b00c3921e39870fbb70000000000000000000bf9ee186529bbfb00bff3b839552bba80000000000000000030b7a34eedc144df900b9c059f0a70040600cf88669c76d29c100c76131b113eee7700cdf7128574bf2b600c5b1a6f27d06ffb00cd1168f42e568ee00c39bb199739c18800c9d840a9a31102d00c1163e8181e238700c5e4611da84eb0200bb4b1df3765167e00bba9311aa5ea7ae00af54055c2e30773⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨1248,98249,0xbf85ceb7b6c3ccc000000000000000000000000000000000000bbc3aac2d3cda15000000000000000000000000000000000000b3f2f93330cf97900c7d0692381d342900c362f8df6637efb00c7256a001b0358100c1ad1fcd3eaf3e600c53b20f78b6034700bf912d3e4938c9a00c3104dd91a4010f00bd0a411f7d565aa00bf237d770f9faa100b71b299d147862800b3f43bd9976c56a00ab18f0a1c996527000000000000000000000000000000000000bf9c4b73244c719000000000000000000000000000000000000bbe9a08299f3457000000000000000000000000000000000000b54f3096d9be91b00cb966a825ab4e8d00c3730be15988d3900cb00c5eb67a3c5200c1c1fd14a3e325800c913c6b1a1b088f00bfa7ddcba98dadc00c5dc9940cb81c2000bd1dd252d5fb8cf00c1fe2dc832c863900b742039373b24a600b7b5c400434b87200ab77e6c08aef1fd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1546,98952,0xc79ae5d27712a5c00bf7f9f7a4da969300c701b81465b131200bdcf096d114413400c51224f5611eb3800bbb0f29405b7c9900c1d11850f81f11400b917e9e3ba1b54100bdd8dedaf9f86aa00b3017d9a60e77ec00b386d44966ebae800a72f284e8ada9eb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨928,122269,0xb995bd7fa792eb200b9a72598c281e5000b9b2943c06741b400b553e87317069ac00b59852657f5449400b5bf4d9abf4905c30ab870d73bc37db400af162847b18a06900af7ef3054773e4200c516073ad9ce56d00bf376f98177553700c31a1b3864a4f1000bd2cfb6dda94b4b00bfdfefbda15739900b9ba5e2217c65a500bd43663b897934100b5d80a0d52c587900b7f969a161b63af00afbf153588bf0af00ad87a01ee3ebaab00a3604f1814e6127⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨280,119764,0xb589f91ac537ba300b599ff07d269aea0000000000000000000b160c370c97258b00b1a9a6b5b8b55ee0000000000000000000a7f8360fd1dacf400ab43ac271bb2c2000bffa0b4bd32bc6d00bb17d414d5bfde400bf062d9918dc54400b914bf9d98cf4e900bbcb88089b16c3a00b5a53445ed668e500b9463df0a51ad8400b1da691306db9b300b520f4e42b7120500abee57898be77af00a98ec6bda75e286009f782a5a1d3c4e0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨316,118056,0xb193bf29d2a1b0a000000000000000000000000000000000000ad932a0f12c315a000000000000000000000000000000000000a56f9140e7d4fb700bbdde2d04030c3900b70826dff76e79f00b9f7507ea207ee300b50a36dbc021f0500b7c38efc6f8217300b1a0519de264f0a00b54a479f71870e400add970b0ee8e4d700b130eddfbdf65f900a7ae83f4889a35c00a59f99bbe661e2a009b465bb5893984a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨353,117193,0xb7d5e80d8c6c73b00b3029c868fc4efc00b5f23a1c64a4d6d00b10660c6c8a8d4d00b3c0ed859dcc92800ad9a6afe8ee02f100b1444df3010055800a9b6ade8aab66c700ad18622265d9f6f00a30b42ce13475ec00a16da9e9e91573d00958e48b2b9a9daa⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨303,117933,0xa9672e46c41ce0f00a975b42ee49b49200a97f3dff7bf8e6b00a528ad4a0ea089700a566b57a22d246e00a58a0dca9cef3a9309b144e7d835b347009db17dcbf99f335009f2b7a6c883b9a500b3d55044555f40400adfedcd526860b300b1ec71b6f2a882300abff1de44a376a200afb1c6608139b4100a985bd970e418c700ad2a1cdf6635fd600a5a07b86fcbe5c500a7bc9911df1fd0f009f5e1c78494814c009d1a1993a826172009305d00c3149fb1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨247,118985,0xa55dc1cd38fcf1600a56b9a7c1a7d75f0000000000000000000a12a5dd77630d6200a16b8802e33940200000000000000000009786a8d569ea8460099fe5c86acb8b7500afcb41652a0156900a9ee6b0e8f1980600adde1de09136e6900a7eb1b98a8bdc9200aba3b77473a156300a57547b802ee1bb00a925b4073585e5d00a19727e77de110a00a3ec54a4c3573f8009b856267bfcb109009945264a661294b008f253a8afa844d0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨282,119287,0xa1617f50f52f2ac0000000000000000000000000000000000009d4f43708a1e24a00000000000000000000000000000000000095235ac0f36fe3d00abc02cb350e0e9e00a5df2129e719c2c00a9d239b4ad5736200a3dc4d6efeb5f1d00a79b24456b9aaca00a16c82130ce4fcf00a5241faed505d84009d8d3a2cc53e9da00a100e7e895764dc009755cf3504ae33f009557f534c273672008b0211632485663⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨320,119453,0xa7b9abd29a1cc0f00a1d4bb3425a7e0d00a5cab89e10bf09b009fd131a96b5bcce00a3932dd408b3c15009d6190039432be500a11a39077e2437400996a72adc114c74009bd64a55abf2b360091ab68117f03d4a00912fe095c8cf3e800853dbcab4c25c8c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨269,120562,0x9930f7fd3dd83e200993d7ada4378f9f009945b266d2036f80093e934c4f625c4d009527daff6814c400095450ef1a78d6953089c3715b977655b008d5ce8b4c1b85d3008de137398e421fd00a3b4441b73af674009dc9a811e07b41c00a1bf5cd7f7ba6b5009bbeffe2b2b5ae7009f7ffbce19da8d700994b4b8917ede33009d006917f304e2000955796e95156e63009773e7e7696558f008f191821d0fc96b008bd64b480877e140081a554d303d3a59⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨213,121590,0x9526f2344ae8f7f009532c578418cfe200000000000000000008feb4faa5bf994d00912b7469df34d9800000000000000000308741c6b9a54f0a700899d050dabed166009fa53a57a27819a0099b574051abe55c009dacf9ae2fc19c50097a8cfafdb867e3009b6fdaa4077359b00953b0990a1d5e5a0097f6a87dfb746ee00914f78d9f09735400939b9b964655230008b3a090fc397d010089103ec3ab44be2007ddbe75162f0a47⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨244,121701,0x912926a4cca12b00000000000000000000000000000000000008d143747b30fd1100000000000000000000000000000000000083e21c397010720009b96a5d177520200095a4036300a487100999e9adb19f15450093991c0da49b1e60097661f0f45de2480091327ecb942bed30093f294891a57f73008d4756987acd934008fae20334127933008715edd915319590085224ea707dc6880079a96b4b9ad4de6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨271,121660,0x978dc7bd3208b300091988c3405110ae009595af23ec0b9d8008f8e1d497855ff000935e19631f86096008d2911d6317effc008fe1a1beeae906300892ba4f3e289af8008b8b9fe895bcebd008163c5505237cde008104dba8c38ee2a00750fcd6c990f4e7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨200,122576,0x8901205979bf01a00890ba37414879b60089128ae4bdf91b10083992b40c8f17ed0083ede97f901bc2e00850f194aa809a01307987075c2c444d5007d2662f90abf432007d948499a843b890093873da0d51c05d008d8dfe4fb0951cf00918aba673e1403b008b7e7f67dd2ff20008f4d8614538e6980089173f09e2c7e8d008bb75335f28722300851e6b3e04c332800873ceb8eca54734007dd7eb55b802353007ba2f84b89e7bee00717601a0211b5fe⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨153,123376,0x83f4495c3dc232c008504197d482678200000000000000000007f9fa16c19b7b0c007ff8f6c06f637f70000000000000000030771bd84ee4b7329007960db80a52617a008f78df5d842c0c900897c7b29c72705c008d7a6e54424886000876c6aad7274a31008b40508010da87b00850b0f0b80d6f7d0087b11d3817b016600811a60ef895f236008361a21c0d91195007b0a4e27bb0ebbc0077edd7d15acf03b006daab79b82009de⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨189,123254,0x7ffbb768603c7440000000000000000000000000000000000007bd7b6607e727c800000000000000000000000000000000000073ac3bbe217dae3008b6bfa92ec89e3d00856e478143c66f100896ea26f01d34470083609ff2f79c1ca008739527fe65750d008105c117460655b0083b0ba64759566a007d167f2f4d898cb007f74c94552a84b60075dedd0346bbee0007508bbb0b8866f10069811f92ca2c3eb⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,123008,0x8764f2a2d339177008165e55a9421f7400856844aa5abfd65007f59514cc2e3aee00833431bf0372ae0007bffb924cae8416007fa5845d61e41eb00790214a63e457fc007b5ab5284817eff00713cc8e1bb3c7e9006fd09d0d0ac941d0063f6ce4c854e6fa⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,123550,0x77bb46857fd96ee0077cc9c7a3b84b630077d82e256c84d43007363849e7938de00073a9ea9812e6e030073d1b6c9f7763e8006901570394c8d67006bedb5069886b49006d524c6edaf4b9c00835a8bee3dce8a7007d5a41e05dab65d00815a8ce870216a1007b49e5a5fabf079007f22e663058aed90077dfd774ba8fa63007b7d4a02bea53a10073eab992f6d00970077131973b35bda5006d8c4c1139e412f00698c526020285d60059bcc5a94c52301⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,124088,0x73a08a0ff8de89e0073b12a42cd78f0500000000000000000006f51fa774ab01ac006f9d1040bd4df1b000000000000000000063848ca6a594e6a0067ec02833b141a6007f42cc041b6fbc70079417accc0c4020007d41a45d011acdd0077318008eb88f63007b0e466b5185d4c0073bca339989ddb60077699c7eeee7ed1006fce80fbb78a2c100731efebcb876a6700698cfbefb44a25d005f9be21dc9e82c900511339e8e6ff830⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,124009,0x6f92d00ab2050270000000000000000000000000000000000006b6067eb2c356140000000000000000000000000000000000005f7e862604e9a39007b2bbe8f8fc8a7d00752a9839269fcef00792b2b0f521a0d500731c7f285d3491e0075f9059b7864765006f9faa6713afbfd007354a039ecf03e5006ba75e70b7a27ab006f12ee3a362b5bf00651e115afe1ef4c005538580d2237bde00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,124131,0x7716881626ff9a6007115583f443232900751543eee1d056f006f072bdd6b0e5e60071cfb12bd7a1ff7006b798a5ea3ec881006f2ea6048809264006759014ee1f0afe0069b1d0458f85bf5005bbc90029fc65c10000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,125743,0x6717f7b940b3d3f0067296c6836665c00067334e971349eb4006143a04245429c20061b92c8892ec9840061f30b8645c0628005312a8f6eae872c00574fde317e95c170057cbcb5499c2d8d0071fb7bfaab4129d006bf67c0845d6be0006fef767351ba9fb0069d0af24f4fef80006d8c975d792fe1500673a0a9b0504a0a0069d5fe42d45003300630bcd76079a3740063d62bfb718aa1b00590a878398db3000000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,128257,0x61c66f80eb620330061e24d14e9445c000000000000000000005bce807d9c2a1ac005d514047fe8504700000000000000000004d9dc56963e724d00535a5626ce6d66f006db5b3accb7e25f0067ad9ff7f9de37c006ba1e93c4b7d0af0065833e060e8f23b0069448ce6f6081140061f4bbfd346226e006576806d3a61412005d927a19e1aa84f005f8fa20f562d18a005512d634a60a8d30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,130444,0x5d6fe3ff27fc23e000000000000000000000000000000000000578b1c6c8b23f9b00000000000000000000000000000000000049aaaaf9acd459b0069684832677b3c300635efb97e591e9e006751beb77ce8799006135e4c53416ddd006500163a8d04925005d830b6b006de86006120c14ff5e32a000591e8e261277156005b46c27a4b6dd48004f9e09911782a650000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,132438,0x651d2b02a75a0dd005f13ebdd5f791b5006306b2bea59becb005bdd4ff07b51afb005f83c4768f405ad00591db4a9b64ff6d005ba25d55739b46000535ddf13137d5ae0055d12492fd315370045fe1257654de370000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling23 : ℕ := 2898426373639887086926567052268947487541851934640520733648
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 3269008340536631720067482156011519390766026604031504427842
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 3671504558112563858092355054233097482807742523395399566803
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

#print axioms bound23
end Fast.ShareR35K0N25
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
