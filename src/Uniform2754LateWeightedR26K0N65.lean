import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,65,26⟩
def factors := Factors.ofNum 4268 5156 4429

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d343dd4f202e73b00d343dd4f202e73b0000000000000000000d543dd4f202e73b00d543dd4f202e73b0000000000000000000d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨49,65538,0xd5d3a2e55c37077000000000000000000000000000000000000d730ba722571a06000000000000000000000000000000000000d763f92d66073ab00d90fefbce7056d900d50842718096ef600d96af9aa4aa07d400d560df2f7bfb5e200d9e3fe6ec50320700d5d4249b396d2aa00db41db29688215100d7325d49bb0f74700dba447fa91c2fb600d770192e9220cae00dbc1a4f51a7b01c00d301492a85a9779000000000000000000000000000000000000d721a92f7d21f44000000000000000000000000000000000000d779440cab6de86000000000000000000000000000000000000d7b787f590bfb3e00d5757686714efb000d54790f0a82ac4400d5f2726cecee00d00d5b54dc65ef38c400d74c2c9e1ac520c00d721fad313fca7300d7b933bd9f316d900d77b53488b83d4a00d91e29fb3e5626d00d7c6cb3f0a82e1a00d91ea6409b40b5600d3157a91055d361⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨142,65538,0xd79f4d3d38b9a7000d756aeab508b28f00d7c41c33e50835500d77224c0a79f5cb00d7d96e48b818d2e00d778a145182eb0e00d7ccc16299b9f9b00d755917670cfbfd00d76b5251a486b7700d57ca7e8eb2a12e00d3829d4f20298e300cf9dab1f1f55e74⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,68921,0xd5f385236f16ec100d5fa2f0d4d56c9200d5fe8f727acac8900d5319c6675488fc00d549c2c888d60f800d557856bbf6cfac00cf83dc0f6fd2ef200d19b0942ebf923100d3086f79d95973100db889fa4d3cdcbd00d757c40c9d22ed800db6b8753f4d0f9200d7398b8eeebc9a900db395cd4d5aa5be00d700c561e9d978300d9e08b076162f1d00d56040c2a734ebd00d9194e042e1a65f00d32c7e4d8491fd000d38df3108838d7d00c9a0f57325d6a7500d5f035ea62a97c500d5f6dfd440e959400d5fb40396e5d58c00d52f17ccbf024a500d5473e2ed28fca000d55500d20926b5600cf78084a51c8a8900d1951f605cf3ffe00d3057a8891d6e1600d9137e55e38fd1500d755b10c65af0d000d7ffa66c915ca1200d737a003b7f9f1500d7ba3c50ba5665e00d5fe3b8ac74580900d754595037677d900d55dbc28f0eea6600d58ec860ca7abeb00d329895c3d0f6b700d104a8b2455116400c986d88995420a0⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨627,76050,0xd3f518f3b97e2e300d3fc24eb91a9d0b0000000000000000000d30acb734843b1200d31f19a1db893790000000000000000000cd1b990e1f1d5cf00cf11ae38a33893d00db031f1ae58925b00d5b640255c4674d00d9b08ff2a5b165e00d5667ad2b2e0b8600d94ae3ec38e4b3b00d500801e41cbd6600d7bb534d749de1f00d32c6d7ff91005400d5b1fdd6b2e3f0c00cf7ae5cbcff64c100cf1755f7cdd376c00c5f425a787b663a0000000000000000000d3ed7c66dce068800d3f47e92ef840800000000000000000000d30563bbddc63c900d3199813aac34c00000000000000000000cd051f82e5749a100cf05884c5457a3300d76e13a85d2ac8d00d5b0a4771c366c600d732b4867a6011600d561aad2962fc7600d5d691468fc5f3500d3f953375a46e3b00d53c9381280167900d326db8c489d55c00d336ba874d4346700cf6e312ebff531800cb81d8e3fdd3fbf00c5918d9460eee2f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨492,81224,0xd1a5bf2210b70fa000000000000000000000000000000000000cf9895245d9b66a000000000000000000000000000000000000c9de46988df616800d90681b73263f6200d3b1596d50a62b400d798e09f007700400d3494f18ae3eba400d71f7618421e53d00d1ab17f6ed9832300d55aa83dfb011de00cfb4bbc9ba167a900d3228a42de777bd00cb9eaacdcdebe2d00cb54f37df07178200c1facc96bc66ca2000000000000000000000000000000000000d199ec2c59f26eb000000000000000000000000000000000000cf88c57f8ce7490000000000000000000000000000000000000c9a55371347b9e500d57487ff270732400d3a7e0df776106700d52369c10f991e600d3417aadccd953400d39b1e59d71ebcc00d19f33b5a091fa200d1f275ee04fd44600cfa49332eb5611f00cfa3e3bb0988d6f00cb7f0bdeea626a200c7dbb5033e41b5800c1923a3b5dd0e42⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨422,85437,0xd33d44a773eb8f200d15c50b8a200a7a00d1d6b93b9472de700cff15040fc30f1600d13600aade5cc9d00cf262b3f2652fae00cf5729627f3598500cd042d69a5917e800cbf4643a7c8919f00c750dbc512af15800c511bdb3e44f56500bd5919b0ecb227d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨289,89231,0xcb5e9888764588c00cb69015c11be81e00cb6fd78aa1bc23a00c7ce7faa71eaa8300c90c0a408e4002600c92100bd2d9f0f880c11374e605e8c2200c3400caa1f1c45e00c3a8538ec77602f00d33c1cb6f67157100cdf6c5fe90c2e0a00d1baeedea80367c00cd541b70222412e00d10e8675aece76100cb747fedc106cb300cf0d19fdac0ae5500c92e4e1e7b7652600cb48e9ea46cda1000c3e8250df61bc6100c32ee237b46d42300b9ff8c7e716b9e800cb5f762e20444ae00cb69df01bbbd44100cb70b5304bbae5d00c7d01fec6ce8f7600c90cda618bbf2a000c921d0de2b1e37380c1187bf725cb39500c341b5db5763e5a00c3a9fcbfffbda2b00d1952e8a29e666e00cdf7d3df4e63eb200d11d94c9a33ba8a00cd54d474d33bcee00cf5e9ed0f47b29700cb755d936b058d500cd60453f4dd8f9800c92f1e3f78f57a000c9b83468cd252cb00c3e9ce3f2e6365d00c1915cc752f5fcd00bb024c4a895ed11⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨399,92007,0xc7b0859c2a6174300c7bc99bb7242eae0000000000000000000c5280b22f3048c400c55320024c1f0180000000000000000000bdd9a938c976edc00bfbf8821991f65000cf9eaa4cb5a917900cb45b0cdc5ce33800cf19df2d7d71e1400c9ab1917db3063500cd4e463cdcd633800c7c50100d00827500cb4958e3f23956600c56fcfb52852c8200c7b2b24b6b0334a00c138c232f406b6400bfadc7f2304b78400b75ba1c675706350000000000000000000c7b257eef88f90900c7be712e6604ce70000000000000000000c5294305ca60fe800c5546894b37d75b0000000000000000000bdd54b897bd913700bfc061eb54e894400cf0a53c5db5b09700cb470ee2c1c6c6300cd6c4a8de49d70500c9acdf05434651300cbb1e95cceadbe400c7c6dbf1b8bc06500c9aecfb21c8a58000c57122de244705c00c71fcc3193fe56100c139572b58cde3f00bf1ee30bdc3b23900b744413be040ee8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨466,93168,0xc50ed9593b3066f000000000000000000000000000000000000c191194e63c8764000000000000000000000000000000000000bb991f6f2f828ea00cd0255607bef41200c793b8c1420f49500cb5b7d1fc2d3d0a00c70627e4ee6788c00c9994d1a1bb041400c514a7be9f0065500c7944a27ffebfce00c1bf1702c6af10300c50f09cae7e8f4400bd59bf96268357a00bd0e00fa497f3fc00b39152eaf4fa1d4000000000000000000000000000000000000c515d85835e2052000000000000000000000000000000000000c19d316217cb18a000000000000000000000000000000000000bbad50a8c7e839300cf23c2ac97f896400c79d7a0bc68c6ac00cd8873b07ee978e00c70c7821e92464800cbce43341c856fb00c51bab6e9e9011400c9c89a406ce966000c1cb4aef1c5ad7600c7321bef492af8d00bd6559a710cbc7500bf30f0daac41d6e00b385ab73a849e11⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨959,93586,0xcb657f51c5e7a8600c5022d534b465c500c9de93b0545e39500c34e199afadbf7f00c917db9cc863f1d00c15ec384d59ee4400c71005d81d2fb6a00bf1389c20c79db700c35c33bb50e701a00b97b0b47acb1e1200bb59a235e79499600afe0ec333a40e68⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨593,99165,0xbdc2a6c6164434e00bdd0b19e8c829d800bdd9ea9c6f1c19600bb192ef4dc9e52000bb437cb8f618fd300bb5b97601c4c01500b38d48277e158e400b5912eb9b9630af00b705b90583ec65100c7239f6ea93d3f200c190cb14cd2152c00c57006162ef0df100bfe7b18fda9882100c394949e4e5ea6600bde0332390e17d300c16fb94371da6ea00bb6ae30cee2d9ef00bdb4361a3c0c0ff00b72b22be33b959d00b5d07e579d8880800ad69f4fdb82481d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨319,100272,0xbb1b3b1f480709100bb231ebe2f4609c0000000000000000000b777942cc8c9b8f00b7aa5759d37392d0000000000000000000b13ba5e537d1f0b00b31b9661c72339e00c371417da4d688e00bdf1f8971c2e8a200c1cdc1148aad83600bd2cbc8153e114d00bffaadbaaf2369500bb289ccc8fef32400bdd55248e7edb1600b7cc1a84e376de900bb2d637a0dee66600b3865fb81131a8f00b33b48c737cfeeb00a9bd998161460b1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨372,100422,0xb76f6296064a016000000000000000000000000000000000000b5068e14b08113b000000000000000000000000000000000000af0e1a2fb4dfce300bfd246b9ccbd25800bb37cdceb27f88000bf23a95b862aea100b9795f630043f0a00bd41a7ce9cabab500b776fb34f8472ee00bb2cbaf435b1ada00b52254b3bfc45ba00b784de5b53aaf9e00afb9bfdc818b5d300af888deabc8401100a5fe0bdbbf474c7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨441,100652,0xbd2b16d31c743c100b78c13e21058c7f00bb7505f4d428f9b00b5dda88b2330ead00b998d088df750a600b3d611e58ee2be500b7772a9ae4fb43800b15c727b364ba3300b3cbb08bb440eb600abc21d904e6f35f00abc95d713324e1500a3078e15db927fe⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,101752,0xb10de965664b9e900b1163a89b9355b700b11bb0e5c11144d00ad48eb069870b9a00ad7a30cf9b5eb3b00ad9643f9436bcf380a5bc7f7e19b956000a7c53322d22129b00a92844a1b7a8bd600b981bdd02f3641f00b3f73932ebc8e5800b7daa3ae0eb101000b32aac9f0307f5400b5fd5ed50d9074600b11f699726ca90f00b3c415218fcd82d00ada814b07e4f63600b1052238179792700a952e7d6d10208200a91543d1cbdbcfc009f92ab01e398158⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨278,102606,0xad548c09ee6e43300ad5df6279e14f600000000000000000000a9b9ff6568099bd00a9f53c55f36cbab0000000000000000000a376c7af9af4fa200a5486de2362d0b200b5e50ae6e4361d100b139071be16318d00b5287a8b77f2bfc00af71a2afe7b940e00b33e14d272fdf4a00ad6483cee1ea5f300b11ffdc083acfe100ab0e50deb6ec78100ad696a5cae582a800a5c1c017eb84f4600a5825e00e4605a8009d0b12739291967⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,102639,0xa9bbf0ba771f0e0000000000000000000000000000000000000a737ce012ebb400000000000000000000000000000000000000a14747486fe8fd500b3328a100aeec5800ad88f3b72e0d77200b17751ffa57398e00abd17b16a9ae8f100af953fd1c86212d00a9c50ba406a18a400ad734266896dd3100a7585005311d7ca00a9d81f14e6a342d00a304de011743d4e00a1f0ba33663dc0b0099397ded346873d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102738,0xaf8a03d5c99618100a9f4cf3f934824200ade1ac46135d34c00a92811d52ae200300ad02fd98aba3b5200a71e327b829543a00a9d38724d08fd4f00a3a2ee9f0b853d300a71beb36e4afca0009f1392b24e9902e009f25e19ea9131e60095363309aebb2cc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103359,0xa33fba80f80fe9a00a3496c91bf53e3a00a34fe4f99f3c882009f7fe2e72123876009fb90614f6eb88b009fd95320e3eae42009768a4f864a9bf20099f1ded1d4a8777009b487bd964fff8d00abe675d7bc5f5ae00a733e56f121c66f00ab2624307c8a11700a5672fe3eebb0f800a93676c61b194f800a3542de61babe2800a70f1d3c7e601d3009fed9fd27d01ff300a3339a1d4a72b12009b7aefe6b9eadf30099a65b6826e3bdd008d7a5114cb88a75⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103980,0x9f6f7f878d6544b009f7a670bd87195900000000000000000009bc054a22498726009d024578cb5e66200000000000000000009340dc4270928ad009705bad915bb24100a917e32ab95b82200a360fe8e062f73f00a7509637f53e13400a199ba1d9d86b8400a5621134021f217009f81e1e1b13f3e400a337da6d38c6a1f009d189ea41f3a7e8009f6f6515e63954800978f42a1036560d00930672d5f0f6dfe0085efb019c06ce4c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104270,0x9ba6472a08419e60000000000000000000000000000000000009907c32238f6b1e0000000000000000000000000000000000008f43650826c761f00a53e6a333080ffb009f9115c7c04411100a37d8201c830efd009dcfa21198481dd00a18ec5d34c1957a009bb01ab87b97a7b009f59b2ede3583ad00992b61bd0b716c5009b80e5891707100009332540a1cf9bec0089ca94bf051287900000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105213,0xa1639cdb36e8504009bbe417139a1488009fa498c001e5d6d0099fb776eabf3475009dac39df6adbb810097c695c4f66cb51009b5db3dafde105c0095156f0857459a8009747778fc4340c9008b77d7ecdca17e20000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107716,0x937ed49878d8e20009393d9338bd486700939fbfb7c0e7f69008f1d0289902db5f008f7b890db258b46008faa126fcc3ac480081d0686a110e35f00871bf355f4f1504008784b8803338ed5009d79bbb5010d0830097d554d0e342475009bb0dbfcfaa4792009700998bacc81c200999f2931e4f23a00093a7db8d626a18700972dceb7a3420d4008fc778bd00a53d200918f1c9af81401a0087c2a9006515bc70000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111063,0x8f520b310c9f9af008f6403685617839000000000000000000089cc42ced717ce3008b3d70e02bf95c300000000000000000007d5dcfcb44b4748008324cd08d3eef0d00996f729c95011aa0093c298c1bc8b677009796da635cfb9870091d9d8a1ba264d8009574c85556d07e9008f6fec8d587fe55009303b1fa843f2fb008b733346d60f910008d7280f250a66760083d0b4e8fe4c6530000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113720,0x8b28582551c30b500000000000000000000000000000000000085b61e1519c1d770000000000000000000000000000000000007968b703256631500954cea956b64ead008f94115a050bfe60093679c00aac50ab008d9d9b30ec918750091400a39694cb1a008b357f0c1bcdd20008db42f244e4e5e40087267604bba269e0089494a67fbbf433007f5e0969f58279e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115649,0x911f586723e9ddb008b5a2e8cb595715008f30bf84a542f4900895b1fb32d409d9008d0871b358ed33b0085f50580c03428d00895af1c1cc314b800819e8d4ca9270b90083f2bcdf4adae0b0075af39f383e20dc0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 326609615737363788890835141167736146172997936301355333982976033087

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
