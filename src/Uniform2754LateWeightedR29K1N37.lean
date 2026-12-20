import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,37,29⟩
def factors := Factors.ofNum 5188 9459 5841

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d529131ed952ed0000000000000000000000000000000000000d729131ed952ed0000000000000000000000000000000000000d929131ed952ed000d17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨449,65538,0xd74b127eb535ca000d72478fcf3016a200d7b9dacc273e2f300d7866cd31a42d0d00d926523425a4c6500d902bab778867ea00d986431af23fafd00d951b29682a175600d9f72a361a3587f00d991226a203ac2700d9e63a0606f3e2900d303dc26e8bf149⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨331,65538,0xd93fd65dcc0350e00d942205011f657200d943a12545d6a1b00d907c5065bf06e900d913b52ffbb8f0000d91a828c14696d500d322a10566c0f9400d57619cb628d6a900d5f24656e704c6b00dd46df4e6f0923f00d92c44179e6699d00dd61b32c9f6181800d9429976c60a36f00dd6e65293fdacf300d944a75462162a200dd5c8c755a5b8ce00d91ed38d38721fd00dd031a46133904400d71f2298c69146f00d70bdb059e88a8100cd60578de4f49c600d940c0013ae9a1400d94309f380dca7900d9448ac8b4bcf2000d908a5eb8d7285100d91496152d3b06900d91b637145eb83c00d327f9d7e90783300d578c634a3b0af800d5f4f2c028280bb00dba0cea06b5cad800d92d0c1fa4caf2800dbc3aeb98ad596500d94376b5ff9540c00dbd4b7a322ac39400d94590f7d0fc7a900dbbf2c6a4d2006000d91fb47269f436500db4c52c37600de000d72078cd6722e9700d5451cece78b15900cd66edc173a2766⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨303,69658,0xd7944137ba9ee9200d79863b303282030000000000000000000d5e44bc10cc76aa00d700b3fa9aa09fa0000000000000000000cfd5c5a765af9c200d1eea6bcd3fd6ed00dd48b767b5d87e200d91f14c76a5e13d00dd2c6453260cbe000d901f1b106df4a000dbfb1143ff810e400d79b39be011666d00db765b4869776c300d70a286e7b2c25800d98e20b573c630700d360a33ceb856ff00d1db992bfe57c5600c96e569b882c6be0000000000000000000d796892fab03eab00d79aae5e84d3dcb0000000000000000000d5e6e57d1d3d89200d70209dc78af2b70000000000000000000cfd3eb40f47974c00d1ee8c5909044fa00dba773a8321914300d920a691ddcf4e600db843c7a52f606000d90360b4703bbe000db48bccbcfb7d5a00d79d8640abcb4e000d9e7b71cadeea8100d70b8408d16bd2300d9041994e92ca0500d360d68d47fc41600d12eefa98184ad000c950b29b3e440c4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨287,77556,0xd56d7aa5af110dd000000000000000000000000000000000000d3735d0146549ab000000000000000000000000000000000000cd91a737f6d856200db9560cc65d353400d754b6f3c06002b00db4a46872e17dc000d70f1236de56d2900d9e67f1ebef2b1100d5717c1d19ca9ce00d931f35e8c549b300d38a21c8cf798c200d707a660f747de100cf71825ba2870a900cf0c324453d639e00c5657c3f91e1b47000000000000000000000000000000000000d56fa6e6318bd8d000000000000000000000000000000000000d37445c418fc63e000000000000000000000000000000000000cd86ad8f623758300db070666b7b3ae100d757498aed9db1a00d9ae7a12717585f00d710fd7aa7fa5eb00d93e3a7429dd3c500d573ad809d4acba00d7929ae9bf3ddf900d38b21f3a8fc28800d55ccea5e26700f00cf6c661900f50e800cd5bfe7fd6073e900c5490b226e45b2c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨443,83495,0xd7e22131b4de45b00d52ff9d5e9d1ae500d76d1d955e5090900d3bc346ea946eab00d5ea9a65fce4d3f00d30d5235103231900d513895ffe1fc2500cfe63574118cebe00d18f67d9c856b0b00cb30c3d435f8d5000c957b5d6fdc233600c10edef80e00a23⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨493,88281,0xcf3c34df63a1c1d00cf45bc9b6aae7dc00cf4bfef475cd43f00cb992bd446690df00cbddec955b024cb00cd028ca063ffd1948c3860e77a65b28c00c707fdbb49ac15100c766555275fdced00d71783436c1c81c00d1be9e04854f88800d58b81bb5a0e7ae00d1310fa0d9d833600d3e70b365e2aebb00cf50429faf0a6f400d1e55a2251872e600cd0efa8b28fabc300cf21c2aa3f7cb9d00c7a0124be86b20100c5a25ba92487c3300bd386b3d0832b4200cf3ee78104a890000cf486f3d0bb54bf00cf4eb19616d412100cb9e50fd5c45f4f00cbe311be70df33b00cd051f34eeee45148c3a5c1d20ab8f3600c70d2a65afe6c5c00c76b81fcdc387f600d706420ed8f6b1500d1c1c0c59c44b0600d5755995b7bd65900d13343901dc668400d3ce29c3e59cba000cf52f54150113d600d1d150222413f9e00cd118d1fb3e92fa00cf1c7a937bebdbe00c7a53ef64ea5d0d00c592c37c9f82df300bd466775c9cf24d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨568,91793,0xcb77ddcb7f4680600cb82d07686424490000000000000000000c7ed463bb3f0b3c00c91df878aa64b120000000000000000000c1262a4309c8a6d00c34d917a10658c600d36bc59b51213bb00cf1e11a72f2cc2200d1eecfe54170de100cd76f8c3e33f6d900d1243f4006d7d7c00cb8a6ec2d758d7d00cf1c2cba56321b100c93830a4e5390a900cb688f43ab2861200c3e9c6ea41f123c00c1edf0ff1ac3a4b00b9629fc9f6cbfe40000000000000000000cb7e8e56eafe3d300cb8990fa784632f0000000000000000000c7f93beef3ac58a00c924281ec177ed60000000000000000000c142c8058d85ed400c35acb56be62b7b00d3564229aee81a900cf2251379145a8d00d1d479dbfd1b63500cd7ccabb537bc0e00d115f7048d8834100cb913a28456034300cf107e6e622df0a00c93e81cc0ccaa6800cb5e7d4a1dde2be00c3f7fa7d0aaddc900c1df9dcdbbb96fe00b97235f80403220⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨608,93564,0xc7bf323dd306995000000000000000000000000000000000000c5390e575092092000000000000000000000000000000000000bdd9077b6f5428300cfb83a2f4ee4c1300cb57796e6fe355d00cf26157fb5869ba00c9ba4a6f3aadba700cd55bc0c5477ff800c7c9778b54bb7d800cb490ccfd1f26d400c561d7b6fc21c7800c7a025bd2aa6b3600bfdaa6031204bc600bf14f93a6b6221e00b5603aecbc2d402000000000000000000000000000000000000c7cbd6f9c0d0b5a000000000000000000000000000000000000c5447b4f59ad5b6000000000000000000000000000000000000bf04768950b8cfc00cf9ec12cfdb9b1b00cb5fa4e57432c9700cf16c93181ceb6f00c9c5614548fbdde00cd454d2733c80cc00c7d63d9a8279b5b00cb3b7bc4bd7d57b00c56db87846b052400c7938e5ac3ab7f600bff412bd7cfce8600bf0e3c671ce59e500b577efb3ccaca96⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨819,94536,0xcfaa0d1594adfe700c7a4db565be45ab00cf196644f6b730300c70c439f36d623400cd41a2309113e7d00c51117317f666e000cb2c4981d373d3200c190d3bdc6d27f300c75ec2624a6d8ce00bbaae9709ac646d00bdbfd5469b91dfb00b153b026ee5630b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1129,95552,0xc1144c24e3b56e100c11df606900640200c1244eccde6a7b500bd421ea2eb09ddd00bd7acc93052cf6600bd9b182392aa8a948b567dde398c0e1600b78735f272c0d4800b905aea22f381bc00c935ffdf0818a8900c3df8f08f9ad9cb00c794312ff92cb2d00c32c2e2f4af7be300c5c432704a272b000c128a1bf938728100c39793a3971290700bdaf9670641e7b000bfb9faf5c344fb800b92e1f28822857f00b75877f1f97167e00adf4f14b2c378e100c1144c24e3b56e100c11df606900640200c1244eccde6a7b500bd421ea2eb09ddd00bd7acc93052cf6600bd9b182392aa8a948b567dde398c0e1600b78735f272c0d4800b905aea22f381bc00c935ffdf0818a8900c3df8f08f9ad9cb00c794312ff92cb2d00c32c2e2f4af7be300c5c432704a272b000c128a1bf938728100c39793a3971290700bdaf9670641e7b000bfb9faf5c344fb800b92e1f28822857f00b75877f1f97167e00adf4f14b2c378e1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨481,96364,0xbd32663cb89e32000bd3c79abbfb66d90000000000000000000b9784eacd2519f300b9b7f0f694fa55e0000000000000000000b1f27df9be11a5100b3f3148331105b000c5564db6a207be000c107cd665c8357700c3baf8f3f85bf0f00bf47feefcefc14b00c1ee2486ea0979400bd438073ea71b6800bfc5a7e2b338a7b00b9e265f6eb7e4cf00bd0fdd8e9f86b1100b568f761d16556200b38f195087406e000ab1a156c71183430000000000000000000bd32663cb89e32000bd3c79abbfb66d90000000000000000000b9784eacd2519f300b9b7f0f694fa55e0000000000000000000b1f27df9be11a5100b3f3148331105b000c5564db6a207be000c107cd665c8357700c3baf8f3f85bf0f00bf47feefcefc14b00c1ee2486ea0979400bd438073ea71b6800bfc5a7e2b338a7b00b9e265f6eb7e4cf00bd0fdd8e9f86b1100b568f761d16556200b38f195087406e000ab1a156c7118343⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨559,96348,0xb95eafb9d9bf791000000000000000000000000000000000000b5d81fa71771da5000000000000000000000000000000000000af806c99eb777e100c1779a320c685a900bd217b5cb0d7eed00bfe707f0fc2b1d900bb692d890efdc0d00bf118237e930c4000b967842c425252800bbfd815d47e1c5900b70c7a0d4eadc2e00b938e004d53bd5600b164a549599deef00afb523e5a27176700a7176a446337bb0000000000000000000000000000000000000b95eafb9d9bf791000000000000000000000000000000000000b5d81fa71771da5000000000000000000000000000000000000af806c99eb777e100c1779a320c685a900bd217b5cb0d7eed00bfe707f0fc2b1d900bb692d890efdc0d00bf118237e930c4000b967842c425252800bbfd815d47e1c5900b70c7a0d4eadc2e00b938e004d53bd5600b164a549599deef00afb523e5a27176700a7176a446337bb0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨722,96189,0xbd9e976770388d600b93fc153a610e8700bd0d155d15ed50400b78f38ad3e5d52000bb2da9508cdddb000b58b1862ffe006a00b914ca32613254100b318abcba104d9e00b5410684897a16200ad2631f9f9e590300aba62253ca6cb8f00a1cd6873fd3f3ef⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨391,115282,0xb368cb6aefbf94e00b376ffc1024a12100b38053fedd3540500af52c5ef521a7f200af9271e1708408400afb6b95e0aa8ad648a5ef6f934be6dd700a942e1036ad675c00a9b63a87b8c660800bd8864e69faac1700b7d78b786b98ab800bba7c1e05165ee600b5e7282f0d2ad1300b984b5daacadac900b386af16ad7a6e000b71e672819119f200afcdbedf96ab13c00b1f66a247b5ea4f00a9fcd2d71862cba00a90d352a6b2afda009f204dfecf55039⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨304,112984,0xaf74fa62f4449f400af82bd815a8ef5a0000000000000000000ab777afafbee07600abbd1d21058e1b20000000000000000000a36c82ca924eb9100a59275b65bfac5e00b97adf2047d5eea00b3c710708e3aa3300b7a173c3087cf7d00b1e03836e6fde5200b58905e568d7ea300af8c5aae79b37ef00b32ef512e9d870500abeba2556248dd000af2b79e42a0380500a728bc61eeaa9ff00a53aa231f1b88f9009b4f021a1eb7847⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,111588,0xab95be138e280b2000000000000000000000000000000000000a7c64761cf9dbee000000000000000000000000000000000000a11a8637beffb9c00b57fbdc923ee80100afcc0ad0590523100b3accf2970d819f00aded66158c263b100b19c06e9dfb808300aba115eca13d73000af4648eca91054100a905afddbeba6e700ab4f52873c15be900a31aaa8ff05385f00a16198cec9b6c76009740eacbda48ccb⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨350,110907,0xb1937d50b53501c00abe140b03f3cf8c00afc5696742aa84e00ab0388b1adf47aa00adb54a033c13b3f00a7b7104da67205100ab56c7c418ebb3000a506592e2e352b300a74ddcd993f7842009dae24fb18e9399009d577e85dfe6420009305d37631bcaf9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,111550,0xa3a0a61c5543f8e00a3b02f83aa4892800a3ba63c25f3567c009f8cf5b8c8be3e6009fd727bd05c7fc100a100b7228b2c7ad489720008a2d25a63009977754d8d0bae90099fc9ccb4ab152800adaf09e32a3468700a7fc9a20afb116000abdff4ee3571de400a70f028c28a7d3900a9c63ed48f59c3800a3c15776d94a0be00a75678c574d317d00a10e20ee1dd44a100a32d519b370dcd8009b270d4faaf055a009941b9edf171721008f54ef148ac48f5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨267,112317,0x9fb8f64da45c9b5009fc8863110601ce00000000000000000009bbb3316e450a07009d06424b45aae57000000000000000000093b2e9b3e4a9cec0095d8e617e1d044000a9c587169d3958700a508cc70b37c52300a7f659e22c6e3f000a3190f11b0195f300a5dbdcacf3bc932009fd362ffc82db2e00a36f4ee84e5e2b0009d216b5d6f1dfe4009f68fc0461075ff00975af497fd02cd80095839fef2f01b0b008b924e53312088f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨289,112314,0x9be5af5f108ceb0000000000000000000000000000000000000990df5f46eafd120000000000000000000000000000000000009154049d747d07000a5dfad715cd064b00a116482bda627ee00a50a37764464609009f288df79c9b71600a1fc7c1f780abe3009bf2d0740d31716009f8f7369e9906840099366ceb91d8399009b96f1dfb582d7d00934e9c2e43da81d0091b75b73d32151d0087859b182c64260⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112265,0xa301c0255f840e8009d290eb8bbf06fa00a11e2790bb720e2009b3ca0ab21c2e54009f10decd07613e40099091943cddad70009ba70dc76eed54900953a0701e6d0f7a009798cc172500e48008f03f6f6351c0ff008d9c3cc18bb851400832cf6e58595fbf⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112891,0x9500c90a5fdeed7009509c420b58e44a00950fc26c4ab7377008ff24ad28e01e8f009123f9ccd31711900913c30321929a69008780695d1e67a910089ebc4a73cacce1008b40ed55361f231009f13e921de26fa100993d41df38a13d1009d2fad86c9c048400974e4b9d6c497bb009b1cdb2bc451aa4009513ba7b3bc647c0097aabdd4667d9a600914b6796020cc3200937a3a4a95cdd10008b7085d3443fb9400897977256ddcf43007fa889ecdb6bd78⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113204,0x910b213a7fd5b9d009114598ee5388d200000000000000000008d0cecc19156d3f008d3d1c7fc8880900000000000000000000839cb1b1ce7146e0087158fdfc0eb7c3009b1af1b5644a59f00954471facc02ac8009936a4ba9c50d790093556ff7f4e23cd0097244f2bd4c6ab800911ab1f79d3020c0093c0ae8caeb1353008d5cc3d0ec79ff5008fb6ed30c3cbf5c0087994db4f9ad4fa00852169e9e904ca50075c28617f499086⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112929,0x8d184c4cb78a75b000000000000000000000000000000000000892e9b92deeee980000000000000000000000000000000000007faf82fb38ebce400971d184176969e4009146d937559209900953a0d07b218767008f59955e7f1d6a90093297a65e72d75c008d1ff5fdfbf168c008fcd792304859b100895ea46991c4ea5008bc5e9191341d160083493bab5efc7a8007b68789e84b5bf1006d9c4a6a9969b9a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112926,0x93201b79de1484b008d4a4aefe1e6f6800913cc15baf7961e008b5c071b52be5e1008f29591ce1413e000891d00989cc3648008bbe62e2ece281d00853bbb7c7b7a699008785ddf77d4c988007bf75a8bfbfacbb00719bd35203a4fa200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114388,0x83d194bfa6837a30083ebef7ef1ac6290083fadb86ab24b3a007f519fea4965aa9007fbd32f144caa3f007ff228ec033557f007336fb800ce5e0f00777c48e7d962df80079044cc4293c617008f1d676a5eb8a14008945648fa75511a008d33caef8b0f8a100874e53f8ed57dc9008b1508776396a1000850283356401a5700877c80749d0e394008109cf199ff2a8e0081f81b7ff87e7c400792dc6c9d3160b00000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116669,0x7f9d78c31822f94007fb3a06c8bdafdd00000000000000000007b1d90b875db353007b8209cb8bc1af900000000000000000006dd47d83a645b5e00738823465fe4650008b0b375ddf50efc00852e104e4661a9c008919ed494dae26f00832ec0a6eac64350085ed7ac22afdef7007fc24df5b889a4300834c9813e4b8993007bbfeb80d5c36b7007de2dcfb8d4f2d90075372eb9683173c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118378,0x7b7235d1056fb7800000000000000000000000000000000000077198cf7ff9fbc200000000000000000000000000000000000069e317b16b0d9460085dec6c063b6c0300810ce42a94281cd0083f1b413d5d195f007f0945748d53d280081ac9d3b58d794b007b825ddb44aa4ee007f1ea57136c4f430077716a78768857c0079b8a3b2846b873006fd4caaeb8c8d560000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119610,0x81a08b9129589e2007bd1c09ec687470007fac08a5692f1710079c575c071fcfb0007d6a56a90c38ea00077419b1be56b6320079d5c60f020247c00730f92eeeece83a007553b50f03dc80f006720c355bd5bc260000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 58912744539135498386169172619615381612996578978548474764297169

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
