import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,55,29⟩
def factors := Factors.ofNum 4294 5322 4478

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34e4a9da399cda000000000000000000000000000000000000d54e4a9da399cda000000000000000000000000000000000000d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨64,65538,0xd57ca0c533ce62000d54eac34365ba9800d5fbfcf5213bd0000d5bec3dcf2369bf00d752751509b4db400d7282b450bc192600d7c138c62d70da200d783102a58954b100d922a2bbff0bdf700d7ce55303b64c6800d91f0a0902722fc00d1cc083479d4e66⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨52,65538,0xd77abcaef4d6d3a00d77d5b6b70d431c00d77f13f0a97753900d73d53ea6163ae200d74b02d60d53fd500d752cec0a42818800d1dc9c6a7a6c00700d3f5ff01baacfab00d5428ea800f48dd00db7fc349677936000d7609f1c9862e0f00dba02a2eef8d9bd00d77bcd3dda276b700dbb0e2fead8e34700d78040104d6465d00db9f64900a2aa8a00d757c14a19fcf1500db3d09f220994cb00d56e5a215afba0e00d5e355ead1747cd00cd64435322ad41000d777140aa42cc9000d779b2c7202a27300d77b6b4c58cd48f00d739cf03e21a12900d7477def8e0a61c00d74f49da24de7cf00d1c6d4a6e543d9000d3eb1b1ff018e6f00d53d1cb71baa84100d9134cdd5769b1000d75d7186f426fec00d92af722bdbbfea00d77850f546af67c00d9377e5a81d8ed400d77c976bfcba5b400d92bb3b1f68dd9600d7543c639ab355d00d7c9263365d2cc900d568e83075b197100d349cad93281c8a00cd50a1a65295543⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨58,69321,0xd5fa769264e840400d5ff5791b102c3d0000000000000000000d53bc894edd95ed00d54d114c6d8411b0000000000000000000cfb43c492d773f100d17ab908366ebbd00db91177d3021f5c00d75edba80ecca6400db712dbc80ca1da00d73dd79fb0ae96100db3b64e6b26de6f00d701580f3ed035600d9dc3465784644100d5584940f1edc5300d90ad2ddb42a21a00d1fac6d7dd9de0800d1f1f4360eadc0e00c9bbd68d7a6ad110000000000000000000d5ee4f826271c5100d5f325ad3b1595d0000000000000000000d530f26a0d6b2c600d5421704ac1f0530000000000000000000cf72b2eb8bbb67600d15846fddf2f7b600d9229a643f6809d00d75813a1334bc2800d90c4fce7f5c29800d73749da3bda68c00d7cbd35d78cbd6900d5f676d92d81b4500d75ca6000a438ed00d54d380eb89540200d58786f7c48380100d1d74e084f1084700cf645bad3444d8300c9312443f6de2de⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨55,76976,0xd3ed9acdc22e57c000000000000000000000000000000000000d30a4deaa7d1e10000000000000000000000000000000000000cd9a136dc8bfa7800db05383fc63e6c300d5b8ad233028c3f00d9af4bf2eab7fc100d563e54919a780600d9446a61e334c7300d3f29039fbd6dd300d7a70cada92ef3f00d3188a970909ec000d58ac9705c6717200cf3c3331d5e688600cf44bdbf74c212c00c5f6b80f2b4c017000000000000000000000000000000000000d3d3fb72ff5314d000000000000000000000000000000000000d1eb45a5a130c7c000000000000000000000000000000000000cd3bf5aa4fef8db00d77d2cbb6fa431300d5a8b4f8ab8999900d73bf6d77c4beb900d555353cc5da4c900d5dcee036c9752300d3d8d636b78c3a900d53890a2bfd332900d3038bf7be03dc600d324c7cca412f4000cf091b6cc5a0b8600cbd7180c9d8020300c545965d5dd7f8f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨187,82698,0xd572994a05f547800d386084ac33604f00d51e2e088afb78900d320bfae8dc5f5c00d38ca72c61bd96b00d1662e9744cdb5200d1d5a178746355600cf51ca8344ab3b200cf7e7348c9ff54c00c9f865a5e94d60b00c908eaca2f6cc2000c130dfaf523aaaf⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,87223,0xcdbfb117a3e209a00cdcc5dcd6d24f3c00cdd4b0d5d1fc5ca00cb385b30090bc9a00cb681f389c5c87300cb83569679f99c800c363834eb698c9800c5caf0de340c12300c7338a5037da7ea00d576960b84aba8300d12c994cf4e367900d50ce50787c876200cfa19606359861d00d352bd6dd3d131300cdda5cb18fe3a9f00d15ec59d268e80800cb949bd42f2461400cdcab2edcedd2b500c76351d67db9c2900c5b4b00775d913b00bd573d56cb7caf400cdc0c6ac824c21d00cdcd73624b8f0c200cdd5c66ab06674e00cb396dd5a0d9de200cb6931de342a9ba00cb84693c11c7b0e6cc36aeff969a782a00c5cd65283ee30eb00c734c4753d45fcd00d3e7f83dcd3560500d12d37462d81a7300d3604ba8bb8a58f00cfa27543b8011c400d1bdebe3370256c00cddb72466e4dc2300cfd1f5e0d3d412500cb95ae79c6f275c00cd364c0d47e13b300c7648bfb832540c00c5176ddf794528c00bd5b9f218868a74⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨418,90429,0xcb1c2bf66e2dd5c00cb23c4094a9775a0000000000000000000c7949366b2bcb6200c7cd7b1b060223e0000000000000000000c12547f0a20c89500c3305c9a136002400d3014bae2beb36d00cd9702c617274fe00d1645414358ce3400cd1056cfa40dcce00cfb0a77c6045c0a00cb290bb0daf7ff700cdb6f4edb57f5a000c7f3576371ff80b00cb2cd587285040100c3b3b40e3be2da700c30b62a6121677200b9a316f745330c80000000000000000000cb1d70b852a54ab00cb250c00d28eb7d0000000000000000000c79694dfec3d1e600c7cf9299007a2c80000000000000000000c124bac38cde84000c331d86cd80653500d15007e1493593e00cd98b774590026500cfd419599f9f0eb00cd117d3f818ca7200cf1d5b2bfb3b02f00cb2a55d829d3a1200cd23944006c948800c7f57cda4e36ae400c993e5f8a974c9d00c3b56b1915e7ef500c167f5aacf2367400b988104cc309aef⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨466,91977,0xc76816bcfed4f99000000000000000000000000000000000000c50ebb766a00885000000000000000000000000000000000000bdec0b5419a163e00cf4ace08b423a6d00cb03d614c107f1f00cdc2e43aa893d1c00c9564aa293c7d9700cd0db44cc35435400c76f9524998187700cb0e9b23afa165600c52d73673329da000c76dbc55cbfdccf00bfc39e4bf0de4d800bf3b4461165839500b5bba3a98bb3747000000000000000000000000000000000000c76a38e07a1a529000000000000000000000000000000000000c51030f181484e2000000000000000000000000000000000000bde7ea20e1abf2600cdb08e1032ae21a00cb056ea62772e4e00cd287ee0f30f6db00c9585c55af309f300cb640aeae44e74800c771bdac4c2b6a200c9678e305d070d600c52efdd95e6b68500c5ea79a70dc728e00bfc37c94299762c00bda7e19de5681a400b593bdeec524050⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨549,92911,0xcdd99ba8ecf830200c749c87e371e5a300cd3f29716ba503a00c5acf13d18972e700cb77692b651a1b800c3c299f43badfb200c96cf823c11665400c15b6a2e6c7d5e200c5c8be692a9fc3f00bb97172b7994de100bd7e6bfc99104e800b18ac83586d5983⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨769,94163,0xbfe16e3ff246f3d00bff1602be68f7f000bffbd90f976b1a100bd27d496cf031e500bd58f5002a054e700bd74f2de4cff15b00b575756451f359700b78815b446a063200b9030d1fbdebb2600c7fdeecbda4ef3c00c38cb395704073700c751ffd2020f20100c1f9f90bb73920700c583163ed9dff7300c1017dc4365dc5b00c3685fcf8cdae4900bd86b612311a07400bf9e033491df85e00b9299cfc110045300b77bc7ad456cce400af38c8d874fa79300bfe16e3ff246f3d00bff1602be68f7f000bffbd90f976b1a100bd27d496cf031e500bd58f5002a054e700bd74f2de4cff15b00b575756451f359700b78815b446a063200b9030d1fbdebb2600c7fdeecbda4ef3c00c38cb395704073700c751ffd2020f20100c1f9f90bb73920700c583163ed9dff7300c1017dc4365dc5b00c3685fcf8cdae4900bd86b612311a07400bf9e033491df85e00b9299cfc110045300b77bc7ad456cce400af38c8d874fa793⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,95068,0xbd18245bbc7813200bd20bffe04920e60000000000000000000b96c5f78de4184000b9a4dc66d9e5bdb0000000000000000000b31539ddcca898a00b507dd38ea61bfd00c5284a6dec86c1500bfcb2216f8c7ecb00c3856b0d0a6b28c00bf2278f7cd0944100c1bc237406095e100bd26bf7e76b881900bfa491401976f3200b9ca81b26004ea500bd09ff3d6c651c400b573e94da07d2fc00b3e07ef67adb8b900ab6c6b42d89d4fe0000000000000000000bd18245bbc7813200bd20bffe04920e60000000000000000000b96c5f78de4184000b9a4dc66d9e5bdb0000000000000000000b31539ddcca898a00b507dd38ea61bfd00c5284a6dec86c1500bfcb2216f8c7ecb00c3856b0d0a6b28c00bf2278f7cd0944100c1bc237406095e100bd26bf7e76b881900bfa491401976f3200b9ca81b26004ea500bd09ff3d6c651c400b573e94da07d2fc00b3e07ef67adb8b900ab6c6b42d89d4fe⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨476,95081,0xb9504d6b9050dea000000000000000000000000000000000000b5de6820bb84db6000000000000000000000000000000000000afc2f4d1d56608700c1559ca005ebfe300bd08a9b37291b2400bfc1c6f068673e300bb4ffb66b169d5800bf02396e896b60300b95822ae45ed48100bbf02892ab5bd6a00b70cbfe20297b6e00b9410ce35274a4100b188ed06eab1c3b00b113d775f82429700a782a2cb6ba2050000000000000000000000000000000000000b9504d6b9050dea000000000000000000000000000000000000b5de6820bb84db6000000000000000000000000000000000000afc2f4d1d56608700c1559ca005ebfe300bd08a9b37291b2400bfc1c6f068673e300bb4ffb66b169d5800bf02396e896b60300b95822ae45ed48100bbf02892ab5bd6a00b70cbfe20297b6e00b9410ce35274a4100b188ed06eab1c3b00b113d775f82429700a782a2cb6ba2050⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨585,94906,0xbd8c50163fe7b6200b93347640ccae4500bd054218156e1e800b786816c0b9441d00bb2ba503db9291b00b58e3a76c8a414800b91c38d94c4b5ef00b32a3a4c5b1f13300b55de51cae64a9e00ad66a5bd512cb1300ad24a357cc1c2f800a360fb50691ada6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨334,101004,0xb1e8f0d7eae101000b1f92d2de14fe5400b301eb78892ab8400af1a93003ad229100af48ebcebae1cf600af635436660bd916ca73c3c5c21d1feb00a95f6943d16ad4900a9d3ccc0e59604500bb55ecd8767c71e00b5d06981b24a91800b9a65ba2c20cd7100b513e056efc34fe00b7c2857516c5b9300b3058d5af40710b00b587a7a1ed361a200af74161f80ff8b200b1a9a82e1c5b6db00ab0d83eb955c1df00a96a91e2e0c3154009feef86b7c85a97⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨297,102062,0xaf1f58f7ea487a200af281906bcfb67c0000000000000000000ab5ff30e353023400ab958539bf7b36a0000000000000000000a3fd2ca1490fa9c00a5daee73375c1e500b792cb1126914c600b30e2d5b96014b500b5ed55d55c0317400b13eaf21df8dba700b5068963ae26b2500af2e31f7734f90000b1d14450c4033ba00abb936930f9244600af14b430fcbe94e00a7503f413646bb500a5dbbf7ea33f7c2009d3766336472aa2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨352,102226,0xab5d83777136f21000000000000000000000000000000000000a7d2168e7256079000000000000000000000000000000000000a1a1c17b3e8150b00b3db542c2709ed500af3c59ce5e8ed4f00b3233251b22fe2200ad75ea03e3cb7e200b137a5c517965c800ab6584420731c0b00af177f76ea9319b00a9053a216b27c7800ab524d7ba15bc0400a3652db4089575800a31b26735ecd04a0099546a095a1c40d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨436,102389,0xb11ce66f8cb01ee00ab77cb29896033300af5c55df9c7ca4000a9bb1b2546f3ce900ad73107297072a000a7a461783f3795a00ab4749f0b96741b00a525a145860566b00a777d47a9099432009f504922721f294009f32c57227b8eca0095461620f79e92f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,103420,0xa3c3507b5b1866c00a3d230a3ceb546a00a3dbf5baa888eb400a101ca29f611cc300a12b4f90e88e33200a142f80deb526756c9928ed519139fbc009b41c49d1bbd112009ba9de1d6b0925b00ad58238acf168df00a7bf5fce42a41b500ab9f74b7b2967ad00a703d0c0540d7a000a9b1a7ef1e2625300a3e29db459e8a1300a771eb177bff8d100a151fb48e13042500a38e2e3e55a4917009be993d4d9c8d14009b613f19ca9fe170091d869f3919507b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,104204,0xa10c46c0a3fb24500a11455060be1a1c00000000000000000009d4674e1128fa02009d76d245e32f70a000000000000000000095e879603904c190097bc1082d2af35c00a99645508d6b8bc00a5055f5ebd8626a00a7e7bd6f3b60e0500a32e552f2c84fd700a5fdb4f7d6c9cfd00a119f1ec6588de800a3bcdaa797b57c5009d97089d30c42bf00a106a8d2ed7efcc009937163fae2c2a70097d92a53422212b008f2f58871b1c9d4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨316,104150,0x9d4aa70e7486d5b00000000000000000000000000000000000099b6c89006a883900000000000000000000000000000000000093966bbe1a268ce00a5e29e7e38f526500a1349f9e403d5a000a52270ce09ce19b009f668bb7cca758400a331f62244c9326009d52144df596fbe00a10ef64c909d7b70099ea1d64f5d79a2009d46597760ab155009552f61068f6aed00951db8770d6c8b1008b51a6e8cb6eef0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104146,0xa323f6b64d9daaf009d72955cfa5293600a15f3f0143009bf009bae3dc5a324b30009f70ff7ad32614b009993687275cc0e0009d422aca8409da1009718a9a1f8c36bf009971a8bbca5c7f9009149c2ce624b3ac00913b8efc95a51d900873335dd1d836d7⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104733,0x95aa3c1549b55200095b7e6aaed9a80f0095c10572766eba60091e36b22c196a49009317fd037a3e64400932da0d7be243b400898027bc1613ef6008d1e08a6f7dd56c008d7d397fd32a50e009f55d6aec9ade810099b03226b7e8fdf009d96f98863c0ee00097ef2de45a0a559009ba3a31d8f429cb0095c70f9c76a5534009961fcdd1c0813e00933b3a5b24bd6f0009578936ee2efe7a008db999541e567c9008b9a0d4830ccdb7007f307f90404083e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105317,0x91d5846c6e8642c0091e4574c74ebf4500000000000000000008f0f146e4753ae7008f3b9925a69792700000000000000000008546699b7f14a910089276d373f60516009b77df47337da420095d98c066891cfc0099bd3f79c72a15a00950e18ddf6fe9b30097ca1ae9ab29cde0091ee85b41745bd2009586f8de4693a45008f58cd0c7baf9b30091b561a27f7a0390089c9dabb94bfb2b0083a9390a000389d0077588f9922e4eca⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105503,0x8f0478acf8bc1c20000000000000000000000000000000000008b379c025441a0b000000000000000000000000000000000000814633f32940098009799aaef3bb1a43009301da6ff36714f0095e441e3b1930ca0091258079a77bff50093f08e9590608dd008f0aed89b4735350091a395df4aa504e008b651265e6e1547008dc1eac43b2186c008558d48fc065337007b3d09d7b6c4e6e00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106232,0x93b8bb46e932024008f1499afb953915009301cf963d4664f008d36a9ef0b43784009102849aa69b301008b10de637012ae4008d9dd1ce07e64a9008742c31d23d50d00089781ec0edf83ce007d7b1b70573b4350000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108506,0x85c01ae52f675fc0085d95668743313c0085e79fce1b7da7900814356274afc0b90081b14e56a31444b0081e7722fd93c7b70073d470cf4ee034b00791e6a916c5535d00798818a415e6edb008fc63f1584eeefa008b1a86d757d9957008f021b89384cf88008931f5466ee9e01008be91466299e5af0085f15be19bd8f4400895d5f1894a2b5e008304d315f306f910083bbe6e89d8db260079c692d5dac3e480000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111673,0x8184213c63075ab008199671b26b0f5f00000000000000000007bfa12438e5d3f9007d61ec1c993751800000000000000000006f60d970248adca00752757f1063c252008baf85457a245a4008709154c1a680ce0089dabbac019d6500085149f8a32c29ee0087ae889be16db780081a77f5923fb2cd0085270694d35a525007da007a65bd4a4c007f9335c5c99ce0d0075d4bdf849ac2ae0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114263,0x7d4d99469a5cc8400000000000000000000000000000000000077d5a5f8baecb740000000000000000000000000000000000006b6bd8e4ffe239300877f228aa5825170081d20518f54fa7100859b6a167349940007fd9872a375918d00836a5c2d12c0fe3007d5cf439164116e007fe50ee09c93fe1007941454912f133e007b5f835742ad6df007161138eecaa6290000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116228,0x83442d9138b3d17007d87583d7418833008155a49d00caa00007b854a1a4716bf3007f251bbd8f4837c007914261008ae44e007b792f42e4b69d60073b5f8433a8ce6c0077069cfc87d35690067b2f895421af6f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1712326522681764689861463542414982437577188754620253606691683224

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
