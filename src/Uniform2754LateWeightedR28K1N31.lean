import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,31,28⟩
def factors := Factors.ofNum 5390 10206 6088

private def p28 : Recipe := ⟨0,65537,0xd190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨542,65538,0xd7ca83679bc7bc700d7cbee5d3cb84fb00d7ccdcbee0c6c1500d7fe69913d249a400d904df34b9a37cd00d90819a304a3d0300d727ef2f16437b600d78357ba8999c8c00d7b4f46696d8f7500db2f1c3a2c6da7500d7245cecd3918ed00db84f9054a5d71b00d775b4a65fee6fb00dbe7052bafe4d0600d7cd7f273d095a400dd238803037067b00d90a260f66b63e300dd376ec869e1e8000d7d351515843d0000dba1e744e3ce87900cfc60c8c3211ce500d7cc358d37a291100d7cda082d89324600d7ce8ee47ca195f00d900403b5e218c500d905eaa77932bc100d9092515c4330f600d72a4b3c1aa7dae00d785b3c78dfe28500d7b750739b3d56c00d99cb3d21189ba000d7255adad08182b00db0908b87f68e4500d777053307730bd00db4c31c35410fe900d7cf314cd8e42ee00db8e16aa434df3700d90b318226457d600dba6f9ddb24fdcd00d7d5ad5e5ca82f700db067468509b9a900cfe8ca436da5ab8⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨704,65538,0xd7b6dd29d03023300d7b9a6608917a170000000000000000000d74de842bf4e3a700d75a06e94eebc1f0000000000000000000d32f42a8b25cb9b00d3e050d9eeaafaf00dd03d778229c88800d7d5fb36aeaee7f00dd09fc0fd9405a600d7dc0b995d6bc4c00dd016942e0d67ab00d7bb8dcdf3e5a6100dbc27dfe9356cb500d761d251f57ca2000db2ce440bdd5c6200d530a79c4b4e2be00d3fbabd39089e4500cbadbb159540a6a0000000000000000000d7ba8d51b2e7b4000d7bd590af4dd5230000000000000000000d7512bee449867900d75d554d55c04930000000000000000000d336a53449d83a200d3e86d745a81d5400db66a820a5d141d00d7d975a41af910f00db6fec21b060c2700d7dfbdaad93f7d900db64e1d319010af00d7bf422e20f5ff300db394ee3aa2aa5200d76527838cfbe2200d9a256b92ccf0d400d534eed8bca080900d34fc0fed0ff8aa00cb70bf8729a0d79⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨385,72166,0xd5e84f8907de842000000000000000000000000000000000000d51cf644657232a000000000000000000000000000000000000cfabc44d3ffb54600dbb5464af6bafec00d77936098f5730100db809abb3b8315200d74579bcd91f86400db361fa29b460b900d5ec5237b579db800d9b17e648d2fe7900d529ce5eea5365900d7ab7527e89cd1300d15659ced9ffac600cff9d7a260019e300c73153717ccd61b000000000000000000000000000000000000d5eea725ca7905b000000000000000000000000000000000000d520b0c1e59e162000000000000000000000000000000000000cfabadcb47da44000db309f3d722c72500d77dbc07cf372b100db0ce986a27c17c00d74985655dca55b00d9b32556a2da45000d5f2b1c418810bb00d931aaed3adcc1400d52da1f7534c70500d72e4cc5757146100d15769b57d5867600cf56418a61f9b1d00c72083beef57457⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨490,79533,0xd94fd797bcb379500d5943146d16a2c000d90b53c9a35658000d537f0db6cc1f3000d77d6ec8fe52bee00d396b42f6ff86e100d5cc26db625333000d19449480c76d9800d36f44c6aec1dc100cd32277e36dce2300cb1ee57bd2d989200c1d3da66e5e6116⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨551,85340,0xd102c207ad4e71800d109f4292196eee00d10eae04f815a4f00cd6af500c47c40000cda420296a0204900cdc4b3135936c6e3cc547392845408e300c7f686bbca7d0bf00c95a090e3dee97d00d7994ad100bb4d300d34b6f40c67b07f00d72c45acd6041e400d1d6ea5b4a7362f00d582f893b67a74500d111e649bed664600d3985d4bdd505cc00cdd95ea6b911ccf00d10abf1fc85946a00c99409693fe22c900c7589ca4677a8e200bf01c4795be1b1a00d103771df8a9ee100d10aa93f6cf26b600d10f631b437121600cd6c68a1c318d2d00cda593ca689e97600cdc626b457d359d3cc551ba087ed49e800c7f9e4c2b99017300c95bb811b5781d700d72075a607480f400d34c2d5564233df00d5a9a57bf36bf7f00d1d80226b2d3e6700d5139b4687d799100d1129b600a31e0d00d325889a1dcc9a000cddad247b7ae5fc00cf86fc39fe433a100c995b86cb76bb2300c5f0484b8f0dd0400bf045d37184893e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨637,89539,0xcd42c6ddc869f1f00cd4b8175ea749880000000000000000000c9c11b462f8f45900cb022b9ce0b5b690000000000000000000c1e08f7234de7dc00c5309693f0a99be00d51f8a9bac5efa600cfc8dd8ae24128900d391b650efe3c5400cf3447bf8f6690f00d1ead0fef2c5d4100cd5192b9bdd5caa00cff14293c270e4e00cb188cd5d5cd20200cd4c751887cc82900c5cae201ad20d8a00c38ca2d7700c3dc00bb21969b90cc2510000000000000000000cd449299fa63bd700cd4d516224a80f60000000000000000000c9c453c595f9a3100cb03d6c22ac2e5c0000000000000000000c1edddd9cf659ce00c533d68e8eb968c00d396add29bf4a8e00cfcb0917388c81e00d31dc490c1ed46800cf35ce4f831b83000d15eaa4f479c82800cd5365805652d6400cf65f1599c640e300cb1a416f176634000cbe44a665c6a06c00c5ce733c45be96700c320ddac5a12e7300bb2367b7161aeec⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨677,91878,0xc98a4db206309cb000000000000000000000000000000000000c71c9481de91860000000000000000000000000000000000000bf7dba2e194668d00d16edf295b5291100cd2068b6e211b8d00cff3a7e03f8494a00cb7b2bbbf398e2e00cf291cf8848ea0600c992db3618815dc00cd25450622aec8600c74023a39a128b700c97a70ac909135b00c1a59e9f153241a00bfb6d69d042cd7b00b709163e59ebfdb000000000000000000000000000000000000c98da41fa4b571b000000000000000000000000000000000000c71f78bee791f3e000000000000000000000000000000000000bf87b5a11e579a900d103e9ddfb3f12e00cd22902842fe03f00cf641b99df2807900cb7e1d2f205661b00cda93a18519ed4200c9963a8bcbf079b00cba6b0539b6299200c743278b8c4eca000c913b7c571bcf0200c1ab26bdc28e61d00bf41459621861ed00b70c084da35887b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨737,93441,0xcd3aa3c876513ea00c95de65535d518000cba72510cae665d00c7c29286fe272f700c9ebd6e1bb5633b00c5ce0590b35daff00c7d300923b19b8d00c35037b9101cae400c5121306416a1e000bd2baa763bcbabd00bb2f5e2be033c3100b17c9ad9ffc2eeb⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨549,95330,0xc1c5d7fac19da7a00c1d6315b35b5c3900c1e0ee3129893ed00bdf04d8cee7ad4400bf27b1da0d42f1f00bf42c8c3de5e7ff3cb57a7fa49cb01b600b900aa6325dba3c00b95d6de4666766300cb02492308a35df00c58fee9556a22a200c950c08964813b900c3f3f158013b80300c776704ae9a325a00c1e83ef496e54c800c549e9619a3a59300bf53f969961ffaa00c147ee26ab358ba00b99633901518e7500b7697d56097d69900adf030ec237997000c1cd988535380b600c1ddf1e5a95027600c1e8aebb9d23a2a00bdfd3c096ef5f9100bf2e29184d8084500bf4940021e9c1253cb5b8769e83a49dd00b90a9777f2386c600b9675af932c42eb00cd41176bcd7d17900c595579315b0a0500cba2a35acd31a8600c3faf220a776e8700c9d17d1920f311700c1efff7f0a7fb0400c79a226195fb09600bf5a70a7d65d8d000c397abcf925750e00b9a020a4e175afd00b9c16410354c28600af0a48a8e5f54a9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨845,96987,0xbddf28dcabc791700bdefe448448e0610000000000000000000bb0ee906f79af7200bb4285059f0706f0000000000000000000b3130a8ec3bb60500b53ef28bebb54e000c7182bbf443b3e400c1aeb0301c1ab3200c56724ebd54ec4100c10883b2ad2252100c38925d8e5ee0c300bdfb90a452e5ac300c15be31ee7f9a4c00bb6502eec769a3b00bd7fd2b60196a1600b5d7fe8b93c6b4500b3a18fef54ddee600ab23638afb4a6df0000000000000000000bdf0db9397b6ab800bf00e271d117ef60000000000000000000bb1ddb4f40b825a00bb51fc0186b61000000000000000000000b36e2573a25f3c800b55da957df3611a00c95c4c628692a6400c1bb2dc74e73b6900c7be79a62ded2b400c110aae19d3bf3700c5e8bf4ce3d72e900bf06c841e9b627700c3b07b192be218f00bb74ce1fdb00dfc00bfdd27b2c37982100b5f8945bc6e265c00b7038c97a3a072d00ab65acc1e98d0e0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨966,97600,0xbb03bfc7139395c000000000000000000000000000000000000b74402560f6cde4000000000000000000000000000000000000afaf2a7bdadd00700c328006639d303700bdc5ceab0d08a8a00c179ad39a976e2300bd15b7e62c8721200bf9d49f64990e5500bb0ad8d7949724000bd718a45ac3738200b776d815ed6193500b9a6f6561075af900b1be34dd425f04800afd07da4c9e187900a7146cdaba434f2000000000000000000000000000000000000bb139da2ef38db2000000000000000000000000000000000000b760174dd2992c5000000000000000000000000000000000000b11fec65556bdfe00c56ffa7f156293300bddb845542694ae00c3d58398eeec0ad00bd240f3a51043cf00c300e499367a30a00bb1ae381ac5aee800bfcb66251d57a5800b7940efb68c08a000bd06e7de3efb26c00b1fe6460842110b00b320b8190dfc4f700a76e195bcb45500⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1180,97746,0xc1829508ad24f8100b9fe987ed2aa3bd00bfec6698222c82a00b939d5759a4279700bf0c60f39aa8c8900b72f5fd642aaacc00bbd90b5d7f51c9100b3a17574b3b8c9c00b900d7d46098a3600adbb55bfda0446900af1062fdba895a500a34055b94cf800d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨686,119835,0xb52a740d7ddf02200b536af3a8dafa9900b53eb7b2115552e00b10c8e1c3217e3900b13faa6321fc29700b15cc9a13c0284a3ca775a9fd790c1cd00a9ee2358cc12f1f00ab515d9c5a9832400bf72eadb4703b1f00b9ab4a6a2899fc100bd81256753d2f5100b7a7cf5134ad7ce00bb524864b92a43e00b54430c0af03acc00b7dd48bd02a642500b16f44759d684b100b394479229b5aab00ab88a0c1bcacd6400a988565e365ec70009f7f8f88f3a3b53⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨289,116696,0xb12e3e6b3b5282500b139cfc3f9a936b0000000000000000000ad24d73ae8e6f3400ad5c7727d1a662a0000000000000000000a3fad19c45a5df300a7295781e9c2a9700bb59e54893e712200b58ca5193d69fb900b970cec16b0f71300b394b646cdde1ff00b74f4a522bc51f600b141e5c007b21ce00b3f3801727395ea00ad81a2d25fac14800afdd126a4b427ce00a7bdcbcf834e02000a5a5b839b701d34009ba78fc804a6fb4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨315,114757,0xad430f840549be5000000000000000000000000000000000000a95ba72bacad832000000000000000000000000000000000000a17c7fedcbb278b00b753e3dc03d4dd500b185e7c463028aa00b57125694b6088f00af9632a17efe46400b358197e32a3b4300ad4c6aea30bbf2100b10802a6150c83500a9927c88d08f68200ad05082521170f500a396a9251adf77f00a1c8a755e9885cc0097829c406794221⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨344,113833,0xb35d049f27586dc00ad8ec41d201a37c00b17dd1fc5f4add400aba264f84f681bf00af658462beb025400a9568e6e018e02a00ad0ee9d616c7ed000a587d9ec391567800a7f635608b11dcf009f1b69ece3067e7009da871d76848e0700931430c26809cee⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨301,114512,0xa53b730a089c18600a5479233095161e00a54f884425bd92f00a11a6ee1e275f0500a151d7e4f9b4e1800a1716a521f692373c97520324bd17b8f0099de772429651d5009b46f726e83de2700af6c669fb7d557300a99be87bfbc587600ad8aba490a7a38700a7aa8093997486300ab69ce26d89dcf900a554f4c998e209700a905f1c3bff2e2800a185732384206ba00a3acc2221bf6e2b009b7ca89a49fa62c00996db1bece2aa24008f6dd1723ac7dfe⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨249,115470,0xa1429b0a5d2a85c00a14e8650ce108e200000000000000000009d2db73667b52d4009d69523d0481bcd000000000000000000093f25db6db2884d0097248740d16670200ab7546021d8362600a5a16cb3498914d00a9917443cc8c8f200a3ad779afa58c6c00a76f23e2fc7445900a156d919466608c00a50f0725d2d21ef009d912cedf56cf2e009ff0a0d0c0628410097b49cd63a6efd90095b2bedb8d1b926008ba615ae2129231⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨275,115660,0x9d569dabae068ff00000000000000000000000000000000000099632e6afa7433b000000000000000000000000000000000000917e3837497ae3f00a77e343e892f0fc00a1a89283dae938f00a59b2a127c2c394009fb5abeb668e2f100a37a3b56cc33c49009d606eead845f8e00a11bb786341957000999d5306cc015fa009d0ebcf2f57cd60009394135acb14df00091de5ede2ea3137008787fe10c0de344⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115730,0xa38c00a08f36c3b009db4e7860a7ad1200a1a9a7f4a00b7c1009bc2001802ddcf8009f8690abde240db0099684757b4f3a3e009d20d70264264c7009590371a452d9550099051eac0d95051008f1f053238219d0008daf593e6c6313d008313ab2dc802ae6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116454,0x954de129bf17beb00955a15b49f71d550095623ade3de8b5500912d3086fd1676c009163c63312368c8009182a1ce1ec384c00878a8d0ca3ff1bc008b0801dd9531d26008b5adc3da67178e009f98010e318291c0099c0f95b9e06baa009db269ba89969540097c8ab07f34671a009b8782c6b6ac3c00095679fba648e6c7009916c7fa50537a90091960652bfda0950093c6ebd3fe759b5008b8f68d2e7c76d70089704e1650931c5007f7f46beb392904⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116851,0x914e4edee231ff600915a803221b9bc200000000000000000008d3784df2e6d233008d73af51a4e77a300000000000000000008396ae04d1b42470087241363a218cc3009b934d909f30c670095ba74297aee3b40099ac1b0d33b30870093c1354586c0689009782d8cbe2f3d34009162e693e8e5e0400951a4c0e1d6262a008d9b3e38052d384009100086541a74800087b42d0a9bd7dac00850cb75fcf99ae200754fe0ed572c258⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116601,0x8d5393996b9c7400000000000000000000000000000000000008955adbecce38370000000000000000000000000000000000007fa426bc90b59ee0097889fad89327a50091ae97d29b479a00095a2138f45339c0008fb72bb52d6a27d00937c68c992b91ba008d5d6deeb5f7e9a00911920293077d490089907df020406e2008d0336bb78f89d7008358bc5a56412fb007b1ad67d76f4c78006d0cb80feac54cd⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116539,0x937f947f4899e83008da4c19aea67f97009198039cc9c4e63008bac28ecf7d8705008f709ebca47bdff00894fa4dc3f206f6008d089b12f50eae900855ea647b0060220087b531abd64fffe007be9870db025e4600711716fbe6cb5bd00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117892,0x850aa4e38df11ee00851a29ac259c3f1008522f3134ccb2f1007f6e4d7c06a8fb2007fe5c614ab2dcbb0081104bb9b7bed0300732e70ba31a6ebe007771d6cf98cc3f20077fa4cc4a27dfaa008f70938514f5bad008992499238f5de2008d812ec21678dec00878fe34eb11e8e4008b4e651a97c7c54008528efc5de402ce0087b86d7e2e28160008122dffc6ad2fc0008312be7284205920079257cbff1e4fad0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120045,0x7fd044687e2875d007fe9f77de43256000000000000000000007b2db398a575cf2007b9c8fce24e0d2000000000000000000006dc79f2c96bf1fd00737d5dd4fac10a8008b505ce1d39805f00856c3f1158127b00089588a308fc74b6008361f2e0408469a0087239216a89c0a7007ffafc4f6721af1008379ece05ba6f13007be0d458b307134007f0286fbeca193000752ea28b5a2a22e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121672,0x7b980c1778f93ce0000000000000000000000000000000000007723a3d4bc6c0af00000000000000000000000000000000000069d5d2ac26d55f2008726db2de733b5a00813d6a77a2e6d26008529e48f880a890007f2feaa106800f50081f095a0f4497d7007baa83f32dc1e4c007f3f7c371aaea56007783e1c191c24b00079d0e7965575449006fc7ea39071dfbc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122892,0x81f6e0a59e54c8f007d0d7c34f7f149c007ff662a583fb10e0079fd6f0e0036ba7007d9bb72f6ad439300775c19cf7cc78db007b00e4e163b3ca200731651dc08696b2007562e08c3ae39f8006718d4ce0bc4d3d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 41748324077492140400753004134816178689433071544450704531147465

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
