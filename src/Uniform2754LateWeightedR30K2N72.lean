import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,72,30⟩
def factors := Factors.ofNum 4253 5065 4402

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33e2603b32053600d33e2603b3205360000000000000000000d53e2603b32053600d53e2603b3205360000000000000000000d73e2603b32053600d73e2603b32053600cf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨41,65538,0xd5d7e0a737185c7000000000000000000000000000000000000d733ba637749cab000000000000000000000000000000000000d768ac6236ef77500d91255b045953a100d50a95302b89b8c00d96e30af2e1f4f600d563fd467a640c100d9e85d5ccfefda800d5d8625d144e7f900db44f13cc86903a00d7355d3b0ce79ec00dba918db6dfc42a00d774cc63630907700dbcae9c40cc2d2e00d325ba35d8b533c000000000000000000000000000000000000d71ea73b97c17a8000000000000000000000000000000000000d775a06aa004c84000000000000000000000000000000000000d7b4aa572cdad7600d5721b8175858a900d544134ba1634ed00d5edfc956c92cc900d5b0aa1233f643700d749427d222951600d71ef76e516f1b700d7b59417125310800d777a65855f7c2e00d91c5c9869fe51200d7c3a8aa9ff333b00d91fd78c870b66b00d338bc88431e629⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨126,65538,0xd79ed988f2f757d00d7561bf57f142be00d7c42f9bf9fd32100d77211ecfd6983800d7daa229b31eaf200d779ab9f2f417d800d7d03d7c4b4e71c00d758e11f63a3ac700d773791a3c1e85d00d58c7d1efb0ad6a00d3bc555ecb55bd500cff483864f87f4c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨416,68715,0xd700c0c3e7b685700d70418140c66c4300d70649d2cecb51e00d5407be3ced515000d558de34869112900d566c2fdc44066500cfc6bde128716b700d1c581e990a3c4500d3201f26cc8ef5000db8deebfced3ca100d75cc5a4953a95200db71e7116d6b5a200d73f8b63c9c09e000db40e2161f0879800d707c88963c978600d9f18b644a791e100d56f94000c9ff7900d92a586cbe05a6500d345adec004862800d3e06ad1cb205df00cb00ba9ed11d6ed00d5fda66024ccf1600d7022a803716b7600d7045c3ef97b45100d53d84a89ef6ea700d555e6f956b2e7f00d563cbc294623bc00cfb871af4a6c12600d1be5bd0a1a117c00d31c8c1a550d9ec00d9123c04137cd0200d75a5fed3efd98300d7ff469b16c7a2700d73d51b934de9f000d7bca7fb7d9e6ad00d705daf58e796ba00d759eb5ffd8bb1a00d56c9cc4dcc1ccf00d59ee224001e42200d3421adf88c70c200d134b3e4c79f51a00c9df84ae29ea711⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨647,75675,0xd5092028c487f2500d50cbb4ab648f580000000000000000000d320a50231c430200d3359fcde54cbe30000000000000000000cd52a5d1f689fc700cf36994e7659a8a00db0cacc3e85707300d5c73c5fc85f2c800d9c33c489bd8cd700d576e76395f559b00d95c393195b443500d50f3760c5ce2e000d7d8b729b6578b500d343624dfd26b6100d5d96dcc2629bdb00cfa695808165e3e00cf57802c7a01c3900c73a60e62ec5e1d0000000000000000000d5048f14be69fdf00d5082481b418e540000000000000000000d31a0b16013b2fc00d32ee7729c759d50000000000000000000cd362ef1a2a579500cf2744048eaa06900d774bebd0ed99c700d5c09d997e21e4c00d73a269eb3dc8bc00d5713038cec87cd00d5e62fe2aa8282e00d50a9cb467b2e3400d54b56725fd7ca300d33c96a2c13ed8b00d34c908cbc9effa00cf9693b7e90ba5b00cbd154d220023b800c5f14334da25865⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨499,80774,0xd1ca86477f16d6e000000000000000000000000000000000000cfc5bf62c9e9df8000000000000000000000000000000000000cb2290293c857ed00d9174725d66280900d3ce0b302a177ac00d7b5ec184db36a500d361b9f994e61ed00d736c3d35431c3e00d1d0224dd50853500d57bc87c7de57f900cfe37e85bff71dd00d345ee3694e024c00cbe1e124b03b47800cbacb46763f880000c349ecc3b2e97f4000000000000000000000000000000000000d1bbe4365cf55ce000000000000000000000000000000000000cfb1d1725140be1000000000000000000000000000000000000c9fae3c6ffb58ed00d5852e032211dbe00d3c28e1964babc900d53272270afe66400d35827471274db100d3b45540404cd2600d1c16b8d27a5cdf00d30c02a90fd2d2f00cfcf24c2da2c6cb00cfce2008c27fc5d00cbb8d60b74ca7f600c9255ee44af795e00c300ae78e898709⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨399,84964,0xd3541682858015500d17b33be1eca2b700d1fc11fc00f176400d110ac3ff62d8f700d151f423947c85200cf4667edc09be8600cf7bc56cc611b9b00cd26c6a3f2ae9c000cd1d3fe68f34f5e00c79b100f89b352100c55f57d8945934d00bdd3606c4512ce3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨272,88696,0xcb90f0cdb38b71200cb9c7da8f587c2f00cba413a3858c55600c9118ace9b3583a00c93b39b180c6ef100c952f9d19dbf8908ec1683e11c2d03d900c390ec400f7a93b00c50815ca367403000d35ff8c1a9013d500cf1896da2c6d77300d1f0c087f4ab94e00cd7ec1b6159772e00d132b962ba3fd6900cba93eb2252764b00cf3687c53426c2d00c9620c0c63a261600cb8ae3544aa4c6d00c52f05f9ee3ed2300c3967f49895a98500bb678c45ada47e200cb91eee5fa0b36500cb9d7bc13c0788200cba511bbcc0c1a900c9127e05c0296f500c93c2ce8a5badab00c953ed08c2b374a8ec16e638d68a3d7900c392fa1f51f9eae00c5091cb9d7b3ae900d1be83cd1d34e7600cf192eff65592d800d13cf1d3ea54e5200cd7f93a7769931300cf8952a2079ab8300cbaa3cca6ba729e00cd91fe2b2435d1c00c962ff4388964d000cb04bf9eaf7046400c5300ce98f7e7dc00c30a2e047e4768a00bb6af4c33727d77⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨385,91362,0xc7fe62b1162cf1100c906082153b62d80000000000000000000c56a74104a1688a00c59c306def9c5640000000000000000000bf3d53fc93f04c400c12083c6132410100cfda3be72b9f7ed00cb7590362aa7cef00cf451d9acb3447e00c9eead45699656900cd86895a531fe3d00c90ac9b005a3d6500cb885b0ebce980600c5bd47014ab4b2500c90c389e6bf567900c18e16b144ee53c00c128e883ee63acc00b7f926845525be90000000000000000000c90038de75f55c700c90712975cdca560000000000000000000c56bbf0569606df00c59d8ee2b96defc0000000000000000000bf3a3c1bdb3227800c1209a6b03a017f00cf2d701c6a75b9100cb77213cbb9922b00cd9fc2275135a2000c9f0b449180838f00cbf5828214162ba00c90bd626788e49100c9fb820e16ac7ab00c5beb1d59ccd66f00c75ebe03a1bedb400c18e5ee70de98be00bf87e5c023651f300b7c9fed5145057e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨473,92431,0xc549b8d85ed1b03000000000000000000000000000000000000c1f9018ad4477f0000000000000000000000000000000000000bd18622eb21599300cd304b1f02523e000c7dd228cd54fd9a00cb9d36f9300b3ec00c73930c18fcb89900c9ed7e5026134ef00c5507596721da6400c7f12503408f4f500c31793949621da500c5584f27c631b5e00bdc8ccf6a06c50300bd836893918101700b5283d94660dad8000000000000000000000000000000000000c55299e2057dab1000000000000000000000000000000000000c30433495c4e341000000000000000000000000000000000000bd24f19cfe9612200cf544981c55088600c7e96194cf0322800cdce17a1d9c213600c74127319f33a0700cd13eef4888a23b00c5595bf1b952fdf00cb15f996058521800c31f5583892359700c7810944b29b47400bdd6ea08ab8013000bfb13bca460f0bc00b51eb9452d419f4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨938,92796,0xcbae22f611cfaf300c53baf7ed087fa200cb22c789d19e9af00c39d126d8823cda00c958f4b8e6105bb00c1b9a2dab892a2b00c7562e2c972fe1d00bf659532d27301f00c3c58fb950689e800bb089a3a5144d2400bbf84f161a7764200b1765b6591128d0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨600,98069,0xbf23f7e3a982d3d00bf2cb731822c1f600bf3275e77e14a0600bb7bc45f8a2a1f600bbb24836663510800bbd1580f30521eb00b51fd702ea0f8eb00b72083a695e1d9100b775903c840535700c769329bd8aeab900c1f38950048f77500c5cdb0580b2d27400c134497fe44222800c502564a6cb88b900bf365fe3c5c97f100c1e1b20534384ac00bbe50e04251fdb000bf2b21ff6e45da500b7a99d3d72031bf00b7646b23924c9ac00af1f5b0d634f6fd⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨338,99158,0xbb7caba3ed6301a00bb86c25b4fb4be10000000000000000000b906f10eca3c19b00b92858f4e06262d0000000000000000000b1dd779239b9ec400b3a2f2c9f9c230500c3da7e7e609167500bf41e898a1bb60900c32c819a435062a00bd8a6e935cb8d2a00c14fab5aaad5ffc00bb8dc7724c2dc4800bf3e9bb2514c0bb00b93e8b6a6b545d000bba96b66eca5d2200b51ca5bf6fe073600b3ee47655148be700ab6a62ab47b19f6⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨391,99329,0xb7fea943100f83e000000000000000000000000000000000000b579f52f7b63390000000000000000000000000000000000000afa2004b901b3f600c136ef357b48fd300bba228568ef240d00bf89d9ade2dca0600bb009045c6c3a3000bdb9bf82500a8bf00b90455487d9b50d00bba64e5843547cb00b59f51723b4295700b91a5ef80af686a00b14d2b1bb0fe09300b13ce1d9b68af6100a7a9d13cf82496e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨463,99634,0xbd9d41e11030c4900b912ed2eb9ab33500bd04adab1cb8bbb00b74fcbdd371cae800bb222a580b51d0100b550ef441d72b9a00b90fe69bebb89b400b301591edb6a9f600b5586c73c67629d00ad61982afed2db600ad79b1cc0088abe00a3c4906d6b695b8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨337,100805,0xb18f039986bdea000b19aefd563a1f8700b1a2c4741461b0000adf5cdcf755f46e00af1f4ae7b17aa7600af340708e082a338ea76374512ea54bf00a9693119d2b82a400a9d6a6428549e4100bb132145b2f1a1b00b568481b377798f00b956232aba477a100b3b0c494ca9315900b7749a850e7c3e100b1a81a300273f8700b55184a2b5b2da500af412f62261d31000b193daa550e647f00ab0cd1b89ed9fc000a9c42042a35a2d500a1551673ddbf4ff⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨306,101749,0xaf027b8aedce50100af095ed12a29e680000000000000000000ab59310f617b58700ab8594f45e969300000000000000000000a52e69c2ef3c30900a708c8fdcea7fcc00b764e200509c5dc00b1cdc65f559ba5300b5b86fcb6e78d0900b1138dcd2734acd00b3dec86b75da16b00af0e29aeb82578d00b1b93759edd05f300aba3157e208bed200af1c75124c6e3be00a768940d3277a5900a73faa1a85ac2a2009dc7862638d8fbe⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨364,101898,0xab58db73b487997000000000000000000000000000000000000a7ef5d5d35bf563000000000000000000000000000000000000a30c8ecce6b603100b3d0708cd41b62f00af2a135b0f9788a00b31ea6a7cade43f00ad6452efc01a69a00b138fc7c2d736a800ab5faa6cbba215900af22e864c6cdc8c00a91065d7384f7c800ab79bcc021869d300a3a935ab2a6decb00a3a4f87618380b2009b0ff2a57ff0182⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨436,102141,0xb132a260f809d7d00ab85c5dc12c1b3b00af79538aa6b476300a9d043e474f7d6600ad997e612ba23c900a7c60410cabf72500ab761af53f29e1900a5521d8f7fd155300a7ced7b0676553b009fca4c1cf61339d009ffc3e0f1acccb4009727834d4564763⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,103207,0xa50d6fbfa88e2bb00a515782cd992dc700a51abec6fe7b89900a14ccb1619552b300a17c9add00d195200a197d8ebd5817888e99d9df47d344842009bda58fb4cd2da3009d341bbeee5496900ad96b64d564670500a7fd6bca2858e3e00abee185f20eae4700a72ae6b090ef34e00ab06eb6fe88a12b00a51e56eefa1130a00a7d217ef0b1943d00a1a922688726f8e00a51235ca7dd038c009d5f855c6bb6998009d36ce2fc3421280093c396f921297c5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨286,104009,0xa15f1130543fb2600a1685cc0667690300000000000000000009dcddd9c704ca78009f04384bea5257a0000000000000000000979792d1047c13800995fbab24e1218d00ab07af7c52dbc1b00a546beb3f28051900a93e7924e7ee76000a37db5472b0217200a753171d489659000a16ed45f18ce9f300a532934be164c49009f17ae388040afb00a18565b570d33a40099dc78f68760bc90099bb53d50a529030091310675cc61393⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨343,104020,0x9dd7c0a46f5854c0000000000000000000000000000000000009b4e2a9d0689805000000000000000000000000000000000000956c63325db47f400a7582acda7b315600a1a7828f6ed24a400a5a05b8771d54f9009ff04e3450ae83300a3bdfde7c82e2b9009de0f9d909c4fb500a1975c524126e52009b6ef0feb3ecdf4009f04eee9ec6c3c400971cdc9296ab985009726bc6df71c189008d70c61df2baa0d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104160,0xa3c8b99b2774889009f168914573197a00a313b08d634eded009d4598f0c2aa3e600a125e05a23d73cb009b39179dc7db704009f083a341289f260097cc547e1d91a4b009b435590634a41d009338a781aad40d80093678bbb4da5bd3008978a417c00f047⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104828,0x977a95b2df70e97009785310376d6ac600978c4514003ec7f0093d8451064c874d00950b86d588188cf00951d45ebf7c948c008d4dba59ca18484008f5b00b7baa6e0e008fb54168d1f702700a12c3876ee400d6009b6d3fdcff89a5d009f674b09521ac1b0099a65f218221bbb009d79a41e515cea8009790f51584e7083009b4b8288f822a270095286d080d1d278009786449df6ee7e6008fee7f743a55aa8008fa55d4ac4dff950087206f5a7222041⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105057,0x93f2a677dbab53d0093ff393e297d9150000000000000000000914c6d61eb19b5f009173d3cd26fd9d600000000000000000008b2855b025969d2008d045afc33f63fd009d8106aeee6a96d0097d3ff630b8b5ca009bccc72fe57a59200970f0594fecfe060099e7ae954734afa009503ea9f23ca3f60097b795a7e162ae000918d97d149d582300951890a021ea3c4008d583869347cb17008d301a0eca05a6200838ec62f8d19c4b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104487,0x9143952a82f02a30000000000000000000000000000000000008dc7b80afaea2df00000000000000000000000000000000000087af9afd8d145a40099e1ea20b1e06780095250f3b6bf5a43009921ccc8e2f9c50009355879472ba43300973502f6549071a009149cd70136d673009518ecd6c11dde4008df4637673bd0c20091644c9eccde276008975048ac4b7d85008916b7ce6969092007bde6487525e422⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104455,0x9723b4d37a93e11009162699e427d48400955e0c1094ec8e6008f9b7c49bcb463200937181105882202008d85f32686974cc009145d1d92ec1c64008b136b648cc1391008d7567a1cb23b490085116efe58f6bbc00815f188e3c9163400756c0b20bf788e9⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105849,0x8984c26b5a8c525008996c9fba678f4e0089a0ff548313930008583308a51455b50085e1075ef55b3cc0087079d216401af1007b6bc9046f201e7007fa3a39c6c9324700811e0abc239622f0093588bd3c51c945008da048a0bf675b20091955f9b8484dc4008bd77eb605f9e26008f9b6f7d60915090089a7f4030794dfb008d50e8d0013d6a600871634f5c7db22f0089474a3e4c87abb00814b1aa755ab9ec00796141684b16e0700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107923,0x859e6f5fd20a2790085af6cd3ecfdd960000000000000000000819faaeb80aa9730081ff0fb77dbfc230000000000000000000771204b95f39643007bb0b7ff0fbb871008f7f49021c79b820089cb593c474d5d7008db98d23998487a0087fc5e0c05ebc8c008bb52809697e87f0085bab73e4d56390008960e35e7a6192800831cf802544061d00856a8956826f8a4007d55f4e1681a9760000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109297,0x81b9664d446bb340000000000000000000000000000000000007dd954d057e096b000000000000000000000000000000000000731a8f2c3af5c6d008b989f085baf0370085e71b3ddd052050089d0cf347d962b300850a0111c390a6d0087c5efe3963b52e0081c7855b8e63a1300856a07c53bbf1d4007f1a31f07a671c500816f81232d3fa45007902a7148aaa54e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110464,0x87a722ef3da37570081f623e8c7362ab0085db18552b28cb400810e0474a5fc1020083c59ff406cff6f007dbf0c1d5fbcccc0081589ba5471b8840079e9c0aca5629b7007d2ea27a5aba0fc006f51cb09d5eafc40000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 617418970395114098955397092666102160482637283656895715283200226

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
