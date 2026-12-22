import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,61,28⟩
def factors := Factors.ofNum 4277 5216 4447

private def p28 : Recipe := ⟨0,65537,0xcf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨43,65538,0xd7154690851d0ea00d71600101c5825800d71679e49a20d1f00d753c86be22b74100d75992f62ce47a000d75cdfb15b9ae9f00d72c42b2fed7f6b00d75afa0f7c35af600d77455046ff776200d951613bb71d7e800d546ff3df09164d00d9bc5606e4700cd00d5ae3e5ee74dc6900db222288333dc7100d716cce51cc1c7100db753a79fcc65fc00d75ef7ba9a9336b00dbcb9e252a2f0fa00d783d9897527e5b00dbb619e2f804a3400d18c65a9c10aafd00d7124180065358a00d712faff9d8e6f800d71374d41b571bf00d74fd3849f9e21c00d7559e0eea5727c00d758eaca190d97b00d7272db854406ee00d755e514d19e27a00d76f4009c55fee700d5d5014b38d99f000d54397d6692e59200d734e93e5c3107b00d5a9b0f5055055f00d7936bf6a01e46500d713c7d49df811100d9034a660b652b500d75b02d35805e4700d93d3c75935be2300d77ec48eca905de00d91a02ff457f64300d159e3c5c0dc854⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨68,65538,0xd74f7b0ebf61e0900d751271d9a6e70f0000000000000000000d71bf761869ce9700d723be04a13a9970000000000000000000d38a6f2f532598600d509693a610852a00db5f61513fdc52700d741671e3fbcae200db773e21ad106e800d754ad00d29ad0b00db7fbe8c69ca37c00d7524b867dec16400db6a0909134b4ac00d728bac9cc2eba200db119eb525abbc900d5386b47acb9f2400d5f7cf9dc9d495400cf39d03301ed8430000000000000000000d74681800187f7300d7482916badd1330000000000000000000d711eb426a290d000d7199d9866e8d230000000000000000000d35e62a8e6b752900d3e53535119553900d7ee9051d0c7c1f00d73a3b966bf5b5f00d9087ba6e05588b00d74c9deca2ac18700d90ef1797a1b11200d7494a74211a0a300d900487cdd948ba00d71e8d7baa7878d00d782e517e85d67d00d52122084fd18d100d354f5d9c0b1cd800cd47c98c8433a51⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨52,70019,0xd5c03baceef6502000000000000000000000000000000000000d5260df81ba20a0000000000000000000000000000000000000d16b45c6bead35500db63a5fa12b46a500d73663d771f79d800db45699d16123a300d71790ef3e0213400db14dfce9d94c3a00d5c3353c1ee759300d9a3102b863ee9700d53011af1983af500d7e35c0ad844d9000d1dd642ed9bf1f800d36cec108586cfc00cb1ffa44bbcf00c000000000000000000000000000000000000d5a42cbc6e7faf9000000000000000000000000000000000000d50a71faec4d869000000000000000000000000000000000000d110b8f46bc370f00d7f951433bb51cb00d728f2af84fb5f900d7cfc6481ee666500d709af3f6206b8800d78bb6c19e7d06800d5a7134f10989bb00d72c9fc37d7eef600d5142cfb2f3182300d55accd3428e1fa00d17dce6f4eec6a600cff1d23691cdb0800c946bbc00059803⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨182,77450,0xd744352da41088300d56051f17cbdd0900d70d72c7f589ef900d5192dc7fbae56a00d59986e5b17c5f200d38257ae8caf20c00d510bdb3c2ab78200d1a44dbca35848d00d309ac6fe1689c600cdab3be99d5297f00cd04f17b684d4ed00c54c768f91dd5e4⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨368,82999,0xd118f77682f881a00d11fcd5e5f4ee7400d1244aa81abb83200cdc63f119c38a7800cf00d7075a5d61a00cf11c5acda1d64500c731ed506548b8400c98ca2b8804dada00cb0871c90d41a1e00d78ba2a607321a600d343ba3392f642500d72be9a9d411fa800d1dd4651bcc1e6b00d595a09e1f360a700d12759a8acc055500d3ce1501be4b7ed00cf1c8449533b6ff00d16355509df8e4200cb30ea1f525255800c9b0deb67587b0600c156f210990c01800d1172bdba56b51100d11e01c381c1b6b00d1227f0d3d2e52900cdc249d56b4c5a900cdfdb8d283ce76300cf0fcb0ec1a73dd00c726a417ceb549900c986fe1c3503f6600cb059f7ae79cc6300d51c7259357813400d341efac72070eb00d3b167c8a1478a900d1da97fc605e39b00d32646b65f5bb0300d1258e0dcf3324e00d151a48c6db6c2100cf1a89ab3ac549800cf069da568a9b8400cb2e17d12cad79e00c72dec20f07303a00c14ac723abb5a35⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨425,86812,0xcd8f98a85bcbb3d00cd98b38b59fb3780000000000000000000cb412ebfb6a8b6000cb6736ea12851da0000000000000000000c502e7b0348482100c70b81fe9a4e4a100d538a7016bccc2700cff6cb58466b10300d3c522dca0027d800cf61b3829f59c2300d3241be58c4836100cd9f04de3e971c400d1404785eefa31d00cb806ff08f78ca700cdea6c8dece12ef00c77b806bc712fbc00c5f8dcb6943b91600bda76473d8bc1780000000000000000000cd89cadae45b46c00cd92db1d08491a60000000000000000000cb3a9221693f78200cb6071ae21d3b620000000000000000000c3dce2aab89e01f00c7006855b66149e00d1c2fb326b9c8ae00cff0e08cfce333e00d14881da932e81200cf5d4e3f51fd17900cfa90b8fcce606e00cd9925323a0b9b300cdd4cbd51314e5900cb7990eea6f0d0100cb69870224015cc00c76fde99aab591200c370245d614b03800bd676e951758d3c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨475,88987,0xcb135b8015c8d27000000000000000000000000000000000000c7c2ebac6f209e4000000000000000000000000000000000000c1c0553cbec996700d1c2f11795a245e00cd6721c6afb60da00d13efcd7d338e1900cbeccc0d2cc790c00cf905047b9fe34a00cb18504cc8250d400cda9a408e4bd66400c7ee90ae9f6be5c00cb35b18ed5822bc00c394557ff90e99000c334e23efe8667e00b9bfd1f9365c2cb000000000000000000000000000000000000cb0c3e2d5629ce6000000000000000000000000000000000000c7b287c163dd26d000000000000000000000000000000000000c18effd8e0c919d00cf45c742494c02700cd5ffaa2c5551f800cdcf557c86dfade00cbe21b280011c6400cd23bdfb5803b7200cb1125294f8e7f900cb380a7f9608fac00c7ddb97eae4073b00c7c97c6ee2e5df700c378c20b79fc07500bfba250bd09098700b96ace3cb19bd1e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨445,90668,0xcbbd045f04968d900c9d755e4574ca5c00cb3658506f565bc00c93b1f578dfca1a00c97bfa1df4e16b600c756dd0ef5ea3b500c7845eade2104dc00c512e56fe60cc5100c503755ae160eca00bf4087c097786b300bbfc1fa0b8930ce00b52ec453ac47b28⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92698,0xc3791dfeb59ad9f00c3853fefff1b55000c38d37d4ea5fd9800bfd2d8a30b8e44f00c1104b8f4e364f200c12671a42edb60878b90091df2e9898100bb2dde21a141c1100bb9117120f15ecf00cb7e69609ae717300c72b6ac1cbfa1e200cb0174bbe637d2600c58436f02647e0100c92bf094e1a726300c392a599146a77200c71b28c2cdea38c00c1347fabf95707600c344dd9a23171cf00bbcdd0a81ed008900bb12c789aece96200b1bed3f8fa4a51200c3808afeff61c1a00c38cacf048e23cc00c394a4d53426c1400bfe009b1104519800c116e4165091b9700c12d0a2b3136cae78b92688a90430e8b00bb3a4ba2b16973000bb9d84931f3d9ed00cd8ecbf4768a2e000c7305bd88d4058f00cd0c7cb4533d06800c58ab718c46bbd500cb38ca8bc2b247900c39a12995e315ee00c9274aa9e6acd9b00c13b1832fbb271b00c552c8f8d5c802900bbda3e292ef7ba700bd1e8d865d0400200b1e215aaf2ce384⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,94314,0xbfbbaacb61530f100bfc90434076eaba0000000000000000000bd20c9b94ce09b600bd4d6ea471a06e00000000000000000000b5ab971da53c14a00b7a06fc3e64252e00c7cc0c3102633a200c365a5d0dc9ec7200c730aed3cb9a31500c1c81598d1add5100c55e204a2fd280500bfd2507a30d9f4300c34ce5610c69d9a00bd6b2fb91cfa76d00bfa39b8206f91a800b924a5561b4dec400b7766acc5e6b95e00af1dd18da00320b0000000000000000000bfcebb1f28eb9c000bfdc407db30b4040000000000000000000bd32862aa5cfd6d00bd5fb274862122d0000000000000000000b70409a966ebff600b7ccac90afeec2800c9dfc256bbf56a900c3721af77d86ddf00c93dbcd16ebb74700c1d8c5398cde41a00c76d20bc5d8f0d300bfe5aab70fc0d1700c55b28d50cea02c00bd7dc96fd80f84500c1b59613c13596d00b93bef9b7bd073900b98675afd01741f00af674998e1fcf7d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨709,94763,0xbd0c2795b169f30000000000000000000000000000000000000b97e40174991c97000000000000000000000000000000000000b36c652d55fed2100c50e4043954805c00bfa35b4f7e90b0f00c364f6fa83d58e600bf0b01340cb0de400c19b13b4e51e80c00bd124d10c908a2600bf8b82655a0f3fd00b9acfe83ecc90bc00bd0024b81b20d8100b53caaa3e94ec1d00b3cc1e48929416f00ab38eea0dd11347000000000000000000000000000000000000bd1f719d5b3a089000000000000000000000000000000000000b9a3fa69a75a036000000000000000000000000000000000000b3cbc9ca913606500c719d4947a9573c00bfbb5c95b5aaf4800c574426f8fab9cb00bf1b6939a61878f00c3acb0b50d4fa7800bd25c6457db04c800c19c74a3a1c317200b9d401035e037dc00bf0b1e4ade8a68500b56f972ad6378eb00b5dfd534be9bdf300aba8f57aa603186⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨806,94765,0xc34ab23457f7f1400bd0b2b997d9ff2b00c1b4bd01adbb4d700bb5693f65908bb100bff60637b008dd600b963abe76221fe000bdddbbb4f3109fc00b714dd61dc50c1500bb2876c1f7aa71c00b1813a455a3916600b30512f0983c9b700a7be70e9f8efab8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨470,99940,0xb5c742e63ec035000b5d59726aaf453000b5df005a934642300b319d886baf278000b34488609e7f9a500b35cdaeafbd727778ab83cd41540e07800ad88e7b132a9a3900af02b65878eac6600bf2e5c1b2ba715a00b99beaba6c733ab00bd7a9270bf8fe8d00b7f14125834980b00bb9cc399aac7c7a00b5e569ba3e8f39a00b9745c9d1a85ee600b36c4a0ea6430a900b5b6f3350a6329200af28d0d706721fd00adc2900f42ca41500a5470a17cf5df0e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨313,100767,0xb31b5b4cb0d39f600b3235a91374a8980000000000000000000af73c2ad7fbd9c400afa6d4e0d8df2cb0000000000000000000a92c0dcd6da565d00ab10597f9ba4ed800bb77c165ab7476b00b5f865ae0dd8c2e00b9d37e3fd31909300b52f04bdddc668d00b7fe06a2c95874a00b328ec12e34da7e00b5d557c360e244900afc8cdc9932d9af00b32a219b2eeabc900ab7ba0ffd6f6c1f00ab24839fcd8fc0800a1941f06049d703⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨364,100832,0xaf6b48b3e290f46000000000000000000000000000000000000ad001fd1f503fb1000000000000000000000000000000000000a5f81a2027d3ff600b7d4bd95af6c6df00b3382939674ce8f00b723e1b1139a7e300b177f9524a8d4e800b54005b3e565b9b00af72ecd02661ddf00b328cfc5f261eed00ad1be9f1ecc64a000af7a2209d9e98a200a7a258a3265603400a764513ed990eff009dc22f1d3c590e0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨436,101093,0xb528dc478bdb93400af8789942503c2a00b37060ca96dcd1500add58c1886421dc00b190e1784f3f1d100abc9f149251710d00af6c0602eafb6b400a94dfc4a2e16a9100abb51e273a57d2800a39e003849b6cb600a394e63c4a6882d0099c3b9fb5c97907⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,102281,0xa901cdd4c2df35e00a909e80b032202000a90f3a5379c6eab00a5334db33fdeaf900a56287f8f60fa9000a57d70d83fbfade789d8ab4b4d09f5c6009f9884e6e79c86800a10c5688ab2152b00b179216d39d81ad00abe9e4f23acfaf000afcd3c4077dfcab00ab20c976f2fb32800adeab4b68de83d000a912da70be315b100abadebbe8fb9bf300a58e8446a87da0400a7e489d3868fed800a1338df8174e593009fe561ac11042660097545b560d27450⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨269,103211,0xa53ee005f13457b00a547ed81bd2b0a10000000000000000000a1945065c65bdb200a1cc7481609dded00000000000000000009b489ebc205a9f8009d22a7cfe9f40a800add1c21a0e5f1d100a92b4cff6cc678300ad1ac15482c409b00a75ebc4c63d80b000ab2c777c7ec151100a54e3b216320e9e00a90c68901d2e90300a1f1cf9ef6e734000a5496aaf9613c03009d91755ff6e0658009d4bdd5a46672680093bc2636edce4be⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨328,103284,0xa19796aa00f646d0000000000000000000000000000000000009f183760c4e3e34000000000000000000000000000000000000991940f087b010500ab20961d541a40f00a57062364562e5300a95ecfc0a88715400a3b0e8aded3567f00a7771530d589df800a1a0355edfe812400a5531b0327a45a7009f36a7666cba1ad00a1a65f3a67a1adc0099c6c7be5dc79bc00999de7534f674ee008ffdb7f59693cc0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103390,0xa76b5dd651ccef800a1cbfe511ade61f00a5b903cf103990d00a10dc6102e08bd700a3d59c73a179eaf009f01928b20ac20100a1a22e1dc77ee77009b71a686a16884b009df0bb243b39ed70095d29d7f2774efb0095de8e8c3f3c15d008be8ba5d797e377⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104025,0x9b19fd9b56e9a70009b22b76c0bc2eb3009b288a2876762f200974b28651f18a1700977d92e30a2b7cc00979a1331855528a008f240fc2d589ff000919ee02d7ebee24009312c92d1187dc100a3b8565b354ded6009f1591be3f9c03c00a3084fc173e6a9b009d412c1ea787e3d00a1142d3740b860c009b2c655ec0ca4fe009ddb91b22cce1a20097abfc913f86db9009b073382cc853d500933d8041a0cf3e800914b66cff22f0bd008513f20f21ff426⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104646,0x973f302e78de608009748df86df09c510000000000000000000937d2317934c2cf0093b8bf6a4c4a8d1000000000000000000089fe707df523341008db110ec13e0d2d009ff2941f2e197af009b39203dd1b7c8a009f29a1ab6c268680099688ab2a023b76009d360c3d0b843c000974f8502c029571009b0d8640079463f0093dfd2d7e15499500973723de790bfdb008f4c5e872738b0000898108ebc22005a007d568b3747d7eef⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104904,0x936a287ddf512030000000000000000000000000000000000008fbca986e293639000000000000000000000000000000000000870057cb6df5fda009d174690cc7c87300975e6710615827e009b4c61da9a06697009592124bd08256d00995868e4b9a57af009372c7643b56de20097274c4c5040d52008ffa683fc35e204009343c1c82b1ccb50089fa46c8d9e009e00813d76a21673c1300000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105774,0x9933bc18f74baad009380c619b1f0edf009769e0809bb99d10091b2cd48239374e00956dc06efba1c2a008f82091d802736a009327f920aec710f008bd104917d2e15e008f119c0c0cbc3fb008329eacb852c1110000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108201,0x8b421781d6dc889008b53f0bdbe7965b008b5e0bdb36a3e760085d909916c7ea4600873bbcd69a0cc1a008762bd16d856fcc0079701e6fa48d3a4007dc2277377d20a3007f341fde3f2cc6400954357c3a2a0a44008f906c7664ab9c0009370ba5fe0ea22e008db3821b2a7995100915f6ce1d9d560d008b64eea9ffb9e85008dfab585a8e48b600877b60a8726ca810089495220f617e26007f6538ba6755baf0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111495,0x871a56f1f820ec5008729855c3f592ea0000000000000000000817962d2c15a6e0008305ab6e205a28e000000000000000000075154862a7bac260079d02f525b5ff32009137d430ad18f07008b7d383c573e52f008f57ce29f298e7b00898f00063e5271d008d3938f07c1f8e700873395017cc04850089b0dfd85cfd1f400833299a5d9a4f1b00852f2fca6580a95007b705b124d6ab120000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114140,0x81eb48f1897536f0000000000000000000000000000000000007d63cd096364f9d000000000000000000000000000000000000711dece16c7c9e6008d186712e1487dd0087534fa560a1d63008b2da320f6637de008559b35ee550f5300890ae211fdd6f13008300b22424452920085688fd34e00df2007de1761fccd6c8d00810b82c2a1b6966007715760efb034e00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116091,0x87e0679c97b9d760083207fd0850f0620085fb4d66d7f747200811fdaf2b5215220083b578d54afe8fb007d9bfb99a0dee9400811c55947d5793300794ed74843d6dba007b931fc767c8298006d55d130b74f2cf0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 13933608559779039565545324440172668889969746502353396279565930931

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
