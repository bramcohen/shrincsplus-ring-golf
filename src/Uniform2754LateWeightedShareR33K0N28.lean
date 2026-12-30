import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR33K0N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,28,33⟩
def factors := Factors.ofNum 5394 10245 6096

private def p33 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d541c29faaac109000000000000000000000000000000000000d741c29faaac109000000000000000000000000000000000000d941c29faaac10900d1923347955714b00d141c29faaac10900d3923347955714b00d341c29faaac10900d5923347955714b00d541c29faaac10900d7923347955714b00d741c29faaac10900d9923347955714b00d941c29faaac10900db923347955714b00d9014856b0e6bd3⟩
private def g33 := p33.grid factors row 33 Table.last
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) (Suffix.last factors row) ck33

private def p32 : Recipe := ⟨654,65538,0xd762436de530b6100d739b35886140c700d7d8cf5d208f8f600d7a2c2af663cb8a00d93aeff0535ec3e00d915890f485053400d9a17e30b09bb2000d96a2e1157ca29a00db0cc0215da00a800d9ad304cd9c183600db011a2b695b0ce00d1989f7169b1ded⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨442,65538,0xd950ef65c0ef54d00d95363ef1b4af7b00d95500bd23e191d00d913983b260494500d92065f5736330400d927b1903738fb200d1e7a07226707d700d56eb191ff8815800d5f38d51a04c3a300dd59c443711d40000d93d94c40edf27c00dd75c7f7429d04b00d954d03f9879a7e00dd82705a4912ef500d95619fae06ba5c00dd6e0ad3547c95100d92c52ad9fe7b9300dd0c6b3256170db00d7226e65613529e00d59f1faa62c567d00cbf85285d2ca64600d95218939c8f80200d9548d1cf6eb23000d95629eaff81bd200d914b7f1057ac7000d92185ab52d962e00d928d14616af2dc00d1f541676b1636500d57219cf50b183b00d5f6f58ef175a8500dbdd8e807f2d0b100d93e8e43dc713e700dd0283c2489189d00d955e72cce0f59e00dd0bc09e5a4931900d9574328bc0bd1100dbfcc298f690e4100d92d72637f5debe00db750bfcd896cae00d724228409c9e1100d510e251f73530c00cd02bf4296307d8⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨338,69843,0xd79cfed44d7f11900d7a15c0b420f3a80000000000000000000d5e4143ea4170c500d7015b7886c05b90000000000000000000cf69ecdc63a9e9a00d1c08e08809792100dd548273367dcff00d9291e98cb8a83000dd3605da4db81e000d909d675eef9b6f00dd040777c6f8b3200d7a45a754062db200db7b8736d6a99d300d70b4fe145061ee00d9889432a99adcf00d34dca5a3ca6d4b00d15013542fa6d3700c7e354f628677180000000000000000000d7a011592992cd100d7a471ffc3e04620000000000000000000d5e82f9342331c900d70374ab44b160b0000000000000000000cf71f94886a6dd200d1c5a0e8b519c5b00dbdb2e4d7cfc02700d92b1779638b3eb00dbb219d9b7fdd9b00d90bad7e5123c5700db6d52c214bdd9900d7a772c10e76cd000db0bf008d43cd7000d70d7065851112200d91615e7a380b0100d350a600bc4c1b200cfd050809d9976c00c7d0dcc9461510c⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨322,77952,0xd5667b9b58bc30b000000000000000000000000000000000000d360649f3ffa022000000000000000000000000000000000000cd2538ce908f96d00db979eccced73fb00d755efe0e935d4100db49d4d6925f27800d70deb6218fe2ed00d9e084a8a8d99e700d56a9a5d97a694900d928806aadfcafc00d377b42aa12463c00d5e95e857c1962700cf3aa062a70185d00cd60dc6ca6e054200c3af59117c1ad1b000000000000000000000000000000000000d56a59d9ea894bf000000000000000000000000000000000000d3643877611d17d000000000000000000000000000000000000cd284925b7a6bec00db1e905d5c0553b00d75974c92be14c800d9d1deee8f4442c00d710c1402a0b17e00d954aed4921114800d56e7f7cfd8903400d7a70ff660c1f5900d37bab087db0f4300d55f54274fe538800cf3d2138baeec3100cbf169ee2e1eeb100c3a29f7e934025e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨555,84115,0xd7fb8f78ed3b97e00d5280d39902c1bf00d77c6f8daab1b8500d3ac03e2a7cf48c00d5f6c2fb0e56ccb00d1fcd8074b99f1400d5125269c64623f00cfb8aa5db884a3d00d1731681396e25c00c9beed81d94c02700c7c1c04d9a0483100bf24266749f85b8⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨621,89226,0xcf19739e80e9e5f00cf22746266d7bad00cf285e1698491b600cb4f76d008a828500cb8dc6e6429e82900cbb1482e4f19d5036c1e78b4b005d6a500c571aa2ff658ff500c5fc03b2dd66d6a00d7064b66c1238fe00d1a155292a5108d00d56e3c2a52e081a00d118a77c188302400d3b951bc227284b00cf2c655d54df12000d1a6ffa2165623700cbc7cfe9b85f9c000cdc7667695fcc8400c72857c154a3e8a00c3de03c9191531100bb4e42b744fa17100cf1b987c3a009a000cf2499401fee6ee00cf2a82f4515fcf500cb5366868ec4e0900cb91b69cc8bb3ad00cbb537e4d5368d336c308b61655216c200c578668d12c09c500c7016007fce739e00d7049297d9cac1000d1a3de2f3c957fa00d56e2c2ae87cc9800d11a6dce828276600d3bbc5a33259c7500cf2e8a3b0df5c6000d1ae57666af06a100cbcbbfa03e7c54400cdddedae2787bab00c72bb5efe2d7b7300c3eae461f8b32a400bb5735cab914c09⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨681,93147,0xcb38dd549d4710300cb42cec2d1b53a50000000000000000000c77563b1c1eed7900c7b9d9e174f170d0000000000000000000bf5f62c7b43a3a400c1be1723119295a00d344aa7b975bfdb00cdfb94a8e2a242f00d1b1bd3ddeae7e400cd45bba1d3fa57b00cff1f33c6cf26b100cb49bb8b6453c4200cdce4c789b17a0a00c7e793fdcc6af1d00cb0bc4660d235e200c34fefa3ff81c9f00c10fcebb19ddfd200b7799d6d76b108e0000000000000000000cb3de19ed7868ae00cb47dfbe52db57a0000000000000000000c77de4dea49bc8500c7c2abd84894ce30000000000000000000bf849097bc8d16a00c1ceada58de1bb900d34384b4e03b3ea00cf0117b625b044c00d1b31f16d7199d400cd4a351c89ffff100cff61e5b84ae86d00cb4ed52c9b65a4c00cdd696537b99bd200c7f09938a4bdc8100cb158bd4b68bf8e00c358dd6caad74f100c1181beb6cef36700b789175194a084b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨721,95258,0xc75c3f26909a7aa000000000000000000000000000000000000c3bfce1805beaad000000000000000000000000000000000000bd1189a5fd20b5d00cf721958bfcc54000cb1e9d9c2e5ca5800cde4047407ca59100c968177ea4f854c00cd10613aa189e9c00c765202a6e9877e00c9f49c38ffa576200c501f9ed6e57f3500c72528dc976e59700bf31dec9213a2c200bd2739f0bd8399100b3579f663aa69b0000000000000000000000000000000000000c76526d13259544000000000000000000000000000000000000c3cf168a4fd3c46000000000000000000000000000000000000bd2fb74a9b858ce00cf71611d97ad88500cb24a54253afe4e00cde64dbf1d766f300c97024b13e18e9200cd12eebc8f1e5c500c76e211bac2b6ec00c9fd6986069f43000c509f28827a855200c72e992e233e9b900bf419517c6636ff00bd30d8536adb66100b36f5e5b4ce3afe⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨937,96371,0xcf633eb927c922000c746bf9b9d8aa5600cdcae76f7f33b4400c59621f1481ffb300cbfbe36876234a600c38c63e061a361c00c9c50f1153d5aa800c10ed3f3cacca2a00c5eafbc332e94db00b9e17d385b2bddc00bbd4e1cb4997d7300af271e0b33b5836⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1388,97428,0xbf74fbda6b29bf500bf8302af375a1d800bf8c390a292ec6400bb8f7287727a24300bbdc0a77887d71100bd03d766b5000e800b35466a9c2927a300b5a1669a4787f7500b71b397e3b155ef00c7c696b12793c3100c35cbeddad7dc2c00c721ad19ee1a3e000c1a957ebf1caee300c53964da61ac97b00bf927fc575d914600c30cc86a2d10b4100bd11b02ed4be14100bf083e9a4d15a7e00b748d581569824a00b532c4cd380812900ab83ce3751ebbc300bf74fbda6b29bf500bf8302af375a1d800bf8c390a292ec6400bb8f7287727a24300bbdc0a77887d71100bd03d766b5000e800b35466a9c2927a300b5a1669a4787f7500b71b397e3b155ef00c7c696b12793c3100c35cbeddad7dc2c00c721ad19ee1a3e000c1a957ebf1caee300c53964da61ac97b00bf927fc575d914600c30cc86a2d10b4100bd11b02ed4be14100bf083e9a4d15a7e00b748d581569824a00b532c4cd380812900ab83ce3751ebbc3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨589,98292,0xbb82e798763f4cc00bb90e183b66b0200000000000000000000b7b14ca0e56b5d000b902355b20262350000000000000000000afbbe82723da05200b1fa5dbb7071ae400c3d62192cf5cf6400bf674a79376e5b300c329413cbe58c2d00bdb30f8c4957c0800c1408e0be83318300bb9aa3438079ea000bf1832881dd791200b91dfbcfd687a7e00bb337cdc3e55fbb00b3789bdeb34a6f000b144bc8379b046c00a7a86eac48bc0ec0000000000000000000bb82e798763f4cc00bb90e183b66b0200000000000000000000b7b14ca0e56b5d000b902355b20262350000000000000000000afbbe82723da05200b1fa5dbb7071ae400c3d62192cf5cf6400bf674a79376e5b300c329413cbe58c2d00bdb30f8c4957c0800c1408e0be83318300bb9aa3438079ea000bf1832881dd791200b91dfbcfd687a7e00bb337cdc3e55fbb00b3789bdeb34a6f000b144bc8379b046c00a7a86eac48bc0ec⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨630,98314,0xb79f26ca5cc17cb000000000000000000000000000000000000b500ce0b0405e22000000000000000000000000000000000000ad4c681e962a38000bfe2b87af042f4400bb70dfa3db6ad5500bf31b686d09ca1c00b9c014a26b36b5900bd4be929b0f312400b7aacc93aa385f400bb26cbb002c52b000b529a9e0d61252200b74f05e55414d4f00af5b925309d9a9900ad5b634ebc46e2d00a38cab0bd72c972000000000000000000000000000000000000b79f26ca5cc17cb000000000000000000000000000000000000b500ce0b0405e22000000000000000000000000000000000000ad4c681e962a38000bfe2b87af042f4400bb70dfa3db6ad5500bf31b686d09ca1c00b9c014a26b36b5900bd4be929b0f312400b7aacc93aa385f400bb26cbb002c52b000b529a9e0d61252200b74f05e55414d4f00af5b925309d9a9900ad5b634ebc46e2d00a38cab0bd72c972⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨763,98148,0xbbf25c3672fd7fd00b77d1975237cd4400bb3c043d2fa121d00b5cf638aeb214d700b956a6be94749e100b3b70ea097345ec00b72c0204df558f900b121b3dad1dcdd000b34198b2bd7d34400a9ee9a61e4d485600a93a19bf1937089009f2724084b45f5c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨403,121334,0xb1a0042fc1d7e6500b1b1c1dce42a92100b1bd68b4b9326fd00ad5997be5ffaa9100ada0a2d0bb6a3cc00adc91d8f89d1adf36a370ad7fe60b17800a70de58efa4694c00a772b5ce25969bc00bd144afb8fbc1d000b739b38eb3ddf6600bb1a96500e7ae1700b531b4104ab7a5200b7e4eb75ac96fbb00b1c558e5a00f97b00b5488281311202d00ade2cd6325d718b00aff63d798fa4f8200a7b068aac4e08b500a579dab95786449009b6d23de6ade581⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨297,118523,0xad8f9c052fc74ef00ad9fff6d8745e200000000000000000000a96126f6e0a0c5400a9ac3fee1ac4d280000000000000000000a1037588e006a1500a342346d42cb3d700b7ecb901ffa947900b317f4a7abb041000b701d5300e7c7d100b1177639f0782e800b3c751314d28a2800adab75cac36a21900b143b225219312200a9de81ef2fcef6000ad1a4c26169bfbe00a3e6d4064910f4d00a1a8657d84ed9f000979b0edd1d150b7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨326,116909,0xa99530922d77c8b000000000000000000000000000000000000a5923144219b74b0000000000000000000000000000000000009d8545fe920420c00b3cde3af5c3b86700af0628182f9c03100b1ead9de3cd03d800ad0a54c7259a9a100afbb176dfc95d3800a9a1fee46c3620b00ad44bef9fd125aa00a5da131a371cb4800a92afd39d9def2c009fb441d83db2460009dc63fe6071492c00937125ef26ebaaf⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨361,116079,0xafc23e3546c153300a9fcb5d9e8a5bcd00ade1bf83c909d3a00a90440985d5d3c400abb5615055bd63f00a599a40187ff0e400a93e3421d1c2acf00a1b8c56058cbd3400a516f9f373f0176009b1f70723484b7d00999a5d5598a24e4008de79a055ea0027⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨322,116654,0xa1679a6f7f5799700a176194d05b10f000a17f9e7db74af22009d3148c1ac941c7009d6f9ca9abf139d009d93201ed74e57c36933f5bbbae0a5180095db5674374c06d009746a5d0371309d00abbefdca9f2541c00a5f3a78ef0643ed00a9da3dc7f9966aa00a3f96c0b2796b0f00a7a690a7ff807eb00a1861aeeb4b9b3600a526cef4c3402a3009da9a93bc7f1fea009fc791033a6211700977d1a7f6dad58400954c6ca8853b629008b40cb31264ef6c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨262,117409,0x9d628f278f633e8009d7067a7117d5710000000000000000000993a519b8f2832d00997c5ef0b0b653100000000000000000008fcc2e097f0c9bd00931cdf4cc989abe00a7b5e6ca609af0700a1e46777c3bdcad00a5ce58f36c61f80009fe83e41735c4b300a39c8b37c7067c0009d7a14a4834575e00a1270620a6e63cf0099a891c1f188ecf009d00f1d135c66b30093ae1157538d3d900918469e7caae1a500876d904279ad213⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨287,117412,0x996c921db0fa2a4000000000000000000000000000000000000956825fa65a24a20000000000000000000000000000000000008d5c5711577b0b200a3af2112692e7d8009dd9f19b0af4c3600a1c821eb1dde126009bdf9c825ca861d009f9a62249f8ce2d009977a82b3eb27db009d2b20f368dc2520095a78f8f31c6a560099115cff512ef3f008f837820a0d18f0008da47cdf422ebef00834cb8c098d770a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨313,117352,0x9faf4cf1cf8f0060099d7056a2cb9835009dc882f78115ef20097dcec732fa4e16009b9a603bc7f4a1d0095741d52b24fc860099277960d31264000918cfb8934274e90095009b82fda6db6008b0356301b3458a008981ddf7685d874007dc11cfb12e1e06⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨255,118268,0x9149f84c949315f0091572338ca225d900915fc925bec5325008d162f03edf41f1008d4e51c7ce71679008d6e4e0be1e9adf36832c975942eaedb0085b3537bdf59c01008729f14b73207a9009bb26e824b0c7ad0095d562ff7f1dc420099c6c5f60b7696d0093d4a63274988530097903fca795f1ae009165ad7ae9df96500951419dd4912da0008d829a06bf012f0008fa806698b062a800875b13041d64022008542561f555225b007b34c82535a8d01⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨202,119112,0x8d482b9d3a4f37d008d54d2ffc4d496300000000000000000008921c13a0b103d600895d80f2f19f83e00000000000000000367fb9d458ec202ed0083088ad92199e070097ad06fe33fbace0091cb535f2d408300095beb3e130dde22008fc8bb20374f8960093898d7fe27cda9008d5daa6ca707a7f0091166148ebdc56600898579bbe7c7ce0008be27850caec82800838c26bbc5c7dee0081808ba948e85b40077640eb8040ae7d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨232,119067,0x895458c6c559503000000000000000000000000000000000000854f456b8397b690000000000000000000000000000000000007d5109e746f9ed40093a8e452b69db89008dc4c7bc3a189490091bb860593c3da2008bc445890e75c8a008f8a46db267725e00895e8b314b336b5008d1c976924208a4008588e899f7cef4000890317f1e9c4938007f6b312b06f08c2007da303b9b3bdbff007347d4e8d47b968⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118902,0x8fab5b892bae9520089c5296eda8ac22008dbeb4259b2919e0087c55bf1918926e008b8d38e03b52d5300855e85462199f0b00891bb3eae4ed3360081751120e19ac2a0083ec6ac16eb64670079f762d6de03034007976eb70878dbe7006dc1687031a4513⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,119462,0x813683723bcea2a008142635c6e9607400814a500c224f33f007d07074f587ff71007d39e9165acb38e007d56acd4158dc920071a87959493266000758c263939e380300770ebadafab65b4008ba7fda9a2740130085bffac22ffacbf0089b6f7642ce50000083ba6fef44df79600877eee7964bc5d300814f8f81ccaf5dc0085063bbf3a93d06007d68c094ec7f9ba007f91be378ec34e900773ccfa844699ce00735215957a5a9eb0063b7b9767eafcea⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,120021,0x7d28f80596c1f66007d3482cfe054dca000000000000000000077fdd45cb497b49007935a5a8be0c48800000000000000000006d43d19b29e890b00718bccdb4a580f8008792876eaa8a7260081a7e1b0066c5d100859f18a64657f81007fa15e8cb22e8cd00836a3f6eb460656007d3c78a6e604a5f007ff9cd5fa446f73007959ac10ff95dc3007ba86a025400b3100733e356cd8d3e0300697ef0ede17d387005b26830ee23ea10⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119987,0x7923b786e766656000000000000000000000000000000000000750d07cc0657090000000000000000000000000000000000000693f12c588d3eef00837c9ee206ae7e6007d90d8f95c34361008188fa5c1ec4fde007b8b81856a4ed87007f58331ae8d692400792cc1592b8bfd1007be3bd758b031410075412af46d2327100779a1ff7a54d023006dcc5623dc0c591005f3d0dbd5f45c7200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,120171,0x7f67b12bf823fbc00797a8e14953c6ef007d72211c7b7ac21007773aa0e49a71ee007b40c5d646fed5f0075151170c818fec0077b34b1e1418f8f00710929258c5a43f007345ade2f934d6f006572d23fde762b40000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,121832,0x6fa010a3e2fb7df006fb9af9070420f9006fc8313f8f03c730069f476e978f93a2006b54937d1f0402b006b810dda58beee0005bca33c7995da840061182801483287a00617f86c65d89469007b4c8760ede758500755be23ca18d0dc00794f4443d0b602800734c7f02aa35337007715bd41c18cc30006fd213ad60d8f7200735567c062f0cc4006b9d273591ada2a006d63bb4f46c093c0061bca3650b8f86f0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,124402,0x6b54299a93e8810006b68bf1fc423c4b00000000000000000006568d36303d031b00670601d1c76060c00000000000000000005759232ac42e3d4005d20e36db55e553007722307bae9062d00712cd119f0676f000751dc39e220dd6b006f17d09735f4d270071ca807b48d0397006b765da0ca1fd72006f11b822af3bbe3006738379824b728c00693068a9da80445005dca7f40d9d499d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,126634,0x671518d9dfa5ca60000000000000000000000000000000000006136f9c827db8110000000000000000000000000000000000005363e51683f6b6a0071e208aab3dc073006befc15225086e5006fd1a33b6a2ad540069c34715cbb51fd006d6c5a351ef212f00672353579fc6bbb0069a8de9a5cbb71b0061c03f008b712ce0063f53fa4bcc0ce70059595c045a329330000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,128622,0x6d8064d49188ff600678895b45956029006b6cc22880bf1dd00655df9cb2a7ec42006915c6a2a6cc3de0061b13640813d05d006536106013029a9005d14fbbd18020e3005f66ba278fbbc9c004fa976d2b0f185c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling27 : ℕ := 106814472581650584170985880120904849213460752603636272192664
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 118388061306173541272473593272689789806760985527862077348940
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound27
end Fast.ShareR33K0N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
