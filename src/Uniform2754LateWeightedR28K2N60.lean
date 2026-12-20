import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,60,28⟩
def factors := Factors.ofNum 4280 5233 4452

private def p28 : Recipe := ⟨0,65537,0xcf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨45,65538,0xd7159891ebc9ae700d71652ac489116000d716cce66ca670100d753f7f9541cf6d00d759c75896259be00d75d16d4934b44400d72bb4c4461147400d75a931b204ef6300d7740337d89703a00d951f231de9daa800d547895b812c68f00d9bd025eb6cbb3100d5aee027bcc7e3b00db227f9b863b5de00d717202c3018e6d00db7588aa0f2652d00d75f309d10f29bd00dbcb9d6130f3f0300d78394af5c788a400dbb53491e61374500d1856d4730fb05300d712a352ed1341500d7135d6d49daa8e00d713d7a76df002f00d75017f1d59a4c600d755e75117a2f1700d75936cd14c899e00d726bb2a62b163a00d75599813cef12900d76f099df5371fe00d5d753a455d54fb00d54433eca77174800d736641118fd44400d5aa6a9e5d5fa1800d7954018c61cd6c00d7142aed316279b00d9045ac61eac3d000d75b5095926ff1700d93e45f38d216db00d77e9b157918a6900d91a4e6a99342fd00d1540800982a558⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨70,65538,0xd74ee580683edc200d750921764391c90000000000000000000d71b1d4ffc004d500d722e5b55d0880e0000000000000000000d386024123ea28300d5072f381a34f6a00db5f22e27297c9900d741279758a6a3800db76dbd50c72ce400d7544a706bf647600db7f29b1183daf600d751b6ddabf1d0e00db692ef985a0f7900d727e3a397c64e200db106a1a287dd3800d53633806f6a03500d5eca488b96c31600cf2ffbf3914b25f0000000000000000000d7462151260c05200d747c987698c9580000000000000000000d7115088e33d21100d719050c40c9f720000000000000000000d35b2f39470784400d3e2031de61da1900d7efd6f127d207f00d73a25110a9f95200d909145789b52d000d74c69faf8acfc200d90f6c1b1365acc00d748eb52272c52b00d900862027027ba00d71df65c8adc9d600d78277d2dfb915600d51f8dcc5f70f5300d34e6f6df2b107400cd3efacc52aa74a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨53,70045,0xd5bda4bbcf829b3000000000000000000000000000000000000d5238d8c906b977000000000000000000000000000000000000d163e1c7f51854a00db6259eb14ad1e500d7353576caa230900db44067090b078700d7164ef6032711b00db136b45598ae7700d5c09d387024ca800d9a01dfcf8776f300d52d8c592d8cf1900d7ddf849c73bb3800d1d59167dcf8d1e00d360dd9bc76361200cb135ab1f6f5847000000000000000000000000000000000000d5a2603f739cf37000000000000000000000000000000000000d508c94205fcf9f000000000000000000000000000000000000d10c800276905b000d7f921a264d722800d7281d06a04b0e200d7cf52d16ec4f3c00d708cc29cf4977e00d78af140fe4964500d5a5462fcede22a00d72b839cbda56fb00d512811ad5cd66000d5581cfe72176e300d17949036096e8d00cfe3056b296416600c93adc3f5e57c0d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨184,77495,0xd742f07974d662d00d55e5ac4ebf749700d70c1be86ccfb7f00d517606d734d4ba00d596cfab85478da00d37f4d898960b4000d50e2da5ff3ffcf00d19fd1a8b8b9f2d00d305a8eca56b91400cda29733cee741d00cbf4a98eea3d81300c53d4575b67f514⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨364,83068,0xd1156dcfdcb308700d11c35f32ec80a900d120aa32190718e00cdbe5146311bfdb00cdf91deae1b701b00cf0d4f5aa9eae0600c7275b1ab4fa7f000c9826b99cc7303800cb01ffbece9badc00d788259569a5a8300d340c4ba4470ecb00d728f617424113800d1d85a94e6c346f00d590fee689f829f00d123b309994886100d3c79a9837b4d9e00cf17f09db8e1b9e00d15c607c760a17400cb29a67b4ff819800c99eac3747098ce00c1486fd7daa113c00d113b167299433400d11a798a7ba935500d11eedc965e843c00cdba803e6ddf93400cdf54ce31e7a97200cf0b66d6c84cab000c71c8cd8deb439a00c97d0478e14fe0d00c9fe985cb21438b00d51adfd01cc680800d33f085763a783e00d3ae932bb53041000d1d5c1fa5a2799a00d323e5be711340400d121f6a0e629b0d00d14e0e70f99126f00cf160819d74384900cf026d5652789f300cb26f2eada6688300c72261148d3c32000c13cf8b48750364⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨422,86905,0xcd88a0e74e778b400cd91a1984a4ce450000000000000000000cb39fdf2d5d90fd00cb5f7e99d8f682f0000000000000000000c3f25c189fe23fb00c70383c8c75d52300d5349c499c99cd600cff014ec24e63bf00d3beb36c481fd7100cf5c77a5d9c890100d31f698529df91900cd97e0d765b7b9500d13a3e1f28ef9ec00cb785ea8e2d4d3a00cddee0760bd9f5f00c771094fcd7fa9100c5e3e6a00977b2000bd9411584d535fa0000000000000000000cd830bcaba1582900cd8c0234d15e5070000000000000000000cb33a81a3dfac8400cb59019724c52110000000000000000000c3cb6d7cf7753a900c5f1e63cc9a46b100d1bea2d8787ce8300cfea5ea56c4aac700d144ee5ea4d26db00cf583ad94d657a200cfa3a112c7d273000cd923a7383ec0e300cdcd8b9051a4ab000cb71c8cbf8cda0100cb62481b9edc70100c765f647b43b5d800c363eb53784754600bd5805280d275f9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨474,89090,0xcb0d5098e26e75b000000000000000000000000000000000000c7b70e567d85aa1000000000000000000000000000000000000c1ae523ddc54b6a00d1bb16cb6520c9e00cd60b55aa17d1ed00d138ffd0ea3f7e000cbe33b63771174f00cf8808a509a817f00cb12322476d025000cd9fb6854f3aaa100c7e1f4684adf53000cb2d2435f015f7600c386e1270bb28ee00c326e6a57d394a100b9a92fb80cd5efb000000000000000000000000000000000000cb06821134c8dc9000000000000000000000000000000000000c7a76ef31a77979000000000000000000000000000000000000c17f9bca2f2ba0b00cf412cfe4336a4900cd59d6347abf66800cdc82af2c44217c00cbd8fa525f0822200cd1ead32822718000cb0b56504167b0500cb31ced9b68fb4a00c7d1e66473e3a2000c7be6daea7e134b00c36cbfe3be78c9b00bfa96907a59cf5c00b9599f633983a2f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨449,90771,0xcbb4b9debb1911500c9cd1e43c1183dc00cb3026c443b291300c933d7a099e976a00c973ad651df1fd700c74e2a1d84f1b5800c77ad86378f485800c50ae1281e700c200c3f7b695b86c4ca00bf337fb48e6ea6200bbe3ffb3f5a7db400b51db580de8f462⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,92803,0xc36dc457e791a3500c379977bb0cc55b00c3815b9f3b2c2fd00bfc25476d58134d00c106e744ab23cf000c11c67feacd892976b7e7f0fd13ed1f500bb20743f25b966800bb7fa47d268b39c00cb74b09531a322b00c723ab00e68f34a00c9f52871d7503d400c579993aab77f0b00c9235c354ab434400c386a620aebaf0d00c7123dbeba63cd700c12a0d18d03b1a300c338a38707eed5f00bbb9e60e4fa746400bb043567732574600b1a42de11f7c0c600c374de153a805c700c380b13903bb0ed00c388755c8e1ae8f00bfcee74183f87ef00c10d30aa025f74100c122b164041437a76b917f5c5f8bddd000bb2c307d43ae24800bb8b60bb447ff7a00cd84e2c1ad6b59a00c728684604c365a00cd0577e9e4e5cd000c57fd35f1ed108100cb3005971b9349200c38dbfde01a9a9e00c91e28ada43d63b00c130567e2776bf400c54639a2462717000bbc5a24c6d9c04200bd0f8439920675100b1c5145e30cc13a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94428,0xbfac3a49d580c1a00bfb932711da2f440000000000000000000bd1510106a23ec900bd4049e81a7f03f0000000000000000000b59470bc54b413600b78c3c56a7f2e6e00c7be5feaa2e748e00c35ad798f46b4cd00c727347e0df17b500c1b994c375623d700c552835990ac5b900bfc23b2303dfb8100c340d5e6188262500bd5d19f4ef6ee7000bf9218b8414441e00b91701614891cd200b7604b85f30a28e00af0bc9846eb13d60000000000000000000bfbe5b61cbcb25a00bfcb7d920fc20bf0000000000000000000bd25dac36b8352600bd5195a1c6497e90000000000000000000b5ed0f7a2adc5f400b7b5c836d1325c000c9d1c5d5b53b95f00c366bcce6c856fc00c93408a6084c99e00c1c97d83632508d00c761394ed515d8f00bfd4a2e758d871c00c54ec731b8530cf00bd6eb78eaeafb6800c1a3920b431a59300b92ce27b2d94c9000b96f9ace2539f9f00af4feb101baf78e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨710,94887,0xbd0191f365a0a63000000000000000000000000000000000000b96d2293b99d749000000000000000000000000000000000000b35772e0b3b973000c504fcdf0e4999a00bf94c235e2f277800c35832b37fad63b00bf0141f59cde65500c18b7c5fa2d73a300bd0784fa9e7da1600bf7b4d22e03f8b600b99a43a08fd285c00bbe8c0143a655ea00b52c3c7219f559d00b3af03eef260a0600ab23626e448a788000000000000000000000000000000000000bd13cfed973c68e000000000000000000000000000000000000b990a8dd4054c98000000000000000000000000000000000000b3b17b0572f08ef00c710545c3fc88c600bfab90e4e2009ba00c56727e78c99ccb00bf10d1647964eec00c39cac274acad4a00bd19efdd8264f9500c18bc8dd043e4e300b9bf013ccdf03e000bdfdfd6d1b6f06600b55bde8e4ef11c800b5c1befab4a913600ab8ae491efd1fb7⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨810,94894,0xc33df8de999238500bd004453a6af5e500c1a343e6d34fd1600bb47f80c13b40ef00bfe0d5e00004b8900b9536d29deb6b4c00bdc815d473e988300b706d293fa2368c00bb197a7619807b100b169b5950ceed8400b1e654141390ce400a79b75135bbd630⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨470,100134,0xb5b07830b514c9f00b5be2c44b4c142400b5c72c4614ac20000b309f1a9004d74d00b33285d2c4c4ca500b349a4db61857eb76ab68b5f5de4048e00ad6efc68ebacf9c00ade3fc4c6442a5d00bf2175c2cccda8d00b989ed25653a4db00bd699e2892e0f5e00b7da5ca2330919e00bb8912bfdbf99bb00b5cd4dfa287efba00b9611a130802e9a00b35850dd0ba45ef00b59d3fe6ccdaa1500af15cb8d3ed84b200ada14cf1b380f0200a52bbe474f4358a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨313,100956,0xb30b7e5990b50c300b3131b9a0ade08a0000000000000000000af5c8ea86d39b2b00af8cf27b96b8b080000000000000000000a915819735d406400a9f9b86af9014de00bb6567422a2139e00b5df439726ffc5b00b9bbb46dea6624900b51f3acf3a550d100b7e2a416a7f3e9f00b31868fd4fe2faa00b5ba5f10c62a3dc00afad24104aaf58800b31735baf024dbd00ab617446b0bb93100ab0cc1809423c7a00a16fa21abe1d417⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨368,101017,0xaf54bf895dbcafe000000000000000000000000000000000000abdd5fb779e11ad000000000000000000000000000000000000a5ce30f92bb348f00b7badc43bdb5d0900b3269ef7cf35d8300b7132f057ce312900b16203da6b204a300b52cd71eb8aaf3d00af5bfcbb2cdf09c00b315f084dfa603200ad08ec7f6f037a200af5fe49813a108000a781ff08036d96000a74302514c413c4009d93b75033e98f4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨448,101281,0xb51673d0c8d53cc00af6ed42f5f63bd500b358c7cfcd73bd100adb6d8320b1055b00b1760d1061905ca00abaa4e4738c913c00af522f288c6c96200a934d273a451f7400ab92ea1068f9b7e00a37811f0a51549400a36895f0fd0491100998b0165a14fae2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,102499,0xa7da95a70aa331b00a7e9ab7c01350f400a7f393d33b0713400a517b798366ee3a00a54362f3722558500a55c44cbb38a8ec769d599460fb01dd7009f6c1754b68e20b009fe0819c5b922ee00b15ebaaa622bf8200abc6da1f3059a1700afabd28017fc6b000ab0b565be41865a00adc56883033f37c00a7fa53d12b6fba500ab8aef133e54ab200a56c0edeeaf95d400a7b7d269fbcac7a00a113e06d527ee32009fa4fd5831527ab0097202d2d5aed77c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨279,103492,0xa521f926d0dba3800a52a568a50eb3530000000000000000000a16a9e8982cfe8f00a19e2cd2bd23fe800000000000000000009b1c03e2d6bbdff009bfc6ede3e7dc7700adad191f6d9be9c00a9131f61109f0c200ad03a21e323d7a600a741318293cf70500ab1290301714ad000a53029cab42dda200a7e70e78c94e70c00a1c07db0961114100a52705fd2884dae009d62354052aa229009d1ac2c45360af800937154eb196c570⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨343,103638,0xa16dbe340c51ffb0000000000000000000000000000000000009def8b92350b6f800000000000000000000000000000000000097dd18671430c4800ab06f32ebf1c10c00a54eba460927c9b00a93e56d8d6c45d900a3878d360cfbc0300a752619f60420bc00a175a2639b5257800a52f5f05e151d5c009f1380edb6c8db300a1745900cf5efc6009987eb8bf34780c00995667c35b0238d008f9db8c14c073e2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103822,0xa746ffbb9fae25900a19c88273d872b600a58aebfa5136eb8009fe1360a40f590d00a3a19970624c062009dc7568d30464a400a170133c0967bfd009b419e63afccf9e009dad227dada8b4c00958649e7077f5ae00958304f9a3a5e6d008b7ce04cf93a8f1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104539,0x99ffc34cfc33860009b0798205874c44009b0cbdcad82a27a00972f5dfb64bd7e400975b3b6ce2650e900977407a9650574e008f6bf34758de7ce009196d8023c7ab21009303c0e1e39879700a3926b9b0327f7f009dfa44d327e729e00a1e16bf22e2effa009d23cc8baf8ed64009ff52b8cc463cca009b1026645e42a2c009daddb763e882180097839d3838307ba0099dd231baf3fff20093277b420af5c9a00919fd0b736c10a3008918e0492180218⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104824,0x973ad400ee2541900974389741cb12490000000000000000000938e9c273b490d90093c3a31a95afb4200000000000000000008d30273eac7caf2008f205d2cebfe4c7009fe2691b8a9b106009b2f1acede54026009f20687279b5c0400995dca162e78baf009d2e3f2af1f20d300974982880b211ce009b0a8abcdc719510093e65daf6d4882d009744230f690927d008f86ab7784967d8008f1ded56e97e1e7008571e805087254f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104265,0x9381bf0d7b5c299000000000000000000000000000000000000910449239bd49c400000000000000000000000000000000000089a872a2333b7ac009d1bbad113f2f98009764c50f65a0ff4009b550bbe13c321100959e7c3012be28e00996884a8720fabb009389e8f36ab007a009741a744c96cb6d0091212d11e546cb2009387d533544a0d7008b8e2793d1cbfdb0089e61770c8ef084007d5592679fadec0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104133,0x9945ee33a383c4100939993e0ed6be3b00978760f558642590091dac10e3828a3400959a6827d3b5831008fbbe97fb5279f7009363f453aedc457008d2f2581a846669008f87fd23c0b0a4d00870752289ed9bc30081e5ab1d3eac8f10075b8e75e9cce554⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105396,0x8ba54c518275df9008bb9d2989ad2cf6008bc57195cfa407f0087917358b4497550087f8bc99ef21daf008915cb103b1c18b007d54bf7c8d7efcd008191b934ba3cde900831243de5003f8800956ed4ab9f275ca008fcaa08a7b20aa30093b0817ad5813f5008f03aa0093c125e0091b4a38064fb4a4008bcd5caeb2868d2008f5f9c3766f27a8008925dafc741350d008b43d967362c93700833da924dee231c00799aab62a6478f900000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107346,0x87af06575d035a80087c1cfa356745780000000000000000000839cc2ded90405c008501d8837c3810600000000000000000007900aa743237e05007d9e3ea382da2130091867dd9d8b9e40008be472ec9b8b34f008fc351e0a5472fb008b0c5238adb7807008dbd0a4a5b82c270087ce493ff8ff851008b622a9dda41e0b008521983440d3af800875dfce2daf3588007f47e0ad42849ed0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108618,0x83bb57bb4c03f8a0000000000000000000000000000000000007fcb9c31e6fd9950000000000000000000000000000000000007508aa71482bf15008d8f9da0312e2590087ed4a6879f1c1a008bc88b20d5a1d1d00870df92969d04700089bcf0e90b458cd0083ca79083d284d100875f79cec08c98b008115fcc3c806b7800835d223069017ff0079ef3852701888b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109610,0x898ecc3276afc170083ea5e6dbde72d60087c29d9bf0a31ad008308e71da95f2fe0085aeda34ab7fa68007fb4e5f512feda400834633a43121c3e007bd6b136b3ac001007f1cae2b64159bf00713c66e16b969970000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 807009324893513801095104804456923985217189811299375542551353530

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
