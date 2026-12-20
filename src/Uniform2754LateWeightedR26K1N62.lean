import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,62,26⟩
def factors := Factors.ofNum 4275 5201 4442

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d346b0ea93fffca00d346b0ea93fffca0000000000000000000d546b0ea93fffca00d546b0ea93fffca0000000000000000000d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨53,65538,0xd5d1d25cfef6252000000000000000000000000000000000000d72f73459f6a918000000000000000000000000000000000000d761fdc47459e9200d90ee8861d1aab600d50743767534b9500d96998ff652cfec00d55f8935158429200d9e21fb2bdc95c400d5d25412dc2c48500db408a8e786e54900d731161d350865a00dba24019f6c2aa600d76e1dc5a07379400dbbdceb27059b0200d1e462f4b909e4a000000000000000000000000000000000000d72343c25c41501000000000000000000000000000000000000d77b3d48d686b26000000000000000000000000000000000000d7b9415ee8c031200d5774c464186b2a00d5496aa6fd54bac00d5f4e3937457f4800d5b7c412b584ae900d74dc737b16ef0300d723961c5adb17100d7bb3b3ed7cbc5f00d77d511eb4f16a900d91f41490734e6f00d7c8a6c265cf66c00d91e7e6461dc18700d306e56a5526cfb⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨150,65538,0xd79fee641ed696200d7574a5737ced6000d7c48f1894bf79600d772929927a12bf00d7d96ec63885f2a00d77899ac2a0abc700d7cbcb4268b871b00d7548d506e39ca200d7685153991e53300d57673a17dc82aa00d36b315cd8e68f500cf7b7fcc62f1a66⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69008,0xd5ee3c6ef23c3dd00d5f4e63667167a100d5f94684fac7ec300d52bcb487d7b00f00d543df45e15a73900d551976e25f9b2400cf6976f9769128e00d18a4cd8b844f6b00d1fe36dfc3a102f00db86cf82d29ce0800d75607dfb6b22db00db693faf2895eab00d7375f43f4ad19f00db36907e9bacf8a00d5fc41c6ede366d00d9da042ffa7c85000d55a4c1e8d8ca5500d9129ec4d18b13e00d32293d01cfa3ae00d36d9ab06e3f4ad00c97c37b3d8772d400d5eb26a3f2b190000d5f1d06b678bcc300d5f630b9fb3d3e500d529751125dba9d00d541890e89bb1c700d54f4136ce5a5b000cf5e9c42d6405c100d184df7d681c90400d1f8c98473789ca00d914a375b9414be00d754174ee2c01b300d90078fab3bc93f00d735940fba257d700d7ba3239a963c3900d5f92bfbee58b8e00d752c2e407d692500d557f5e735ed4e400d588f2b48fd4d8900d31fdd2274e607b00cfe3729a250ca0500c965127d48d93e4⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨616,76210,0xd3e9b1ec55ded5900d3f0ae399f360780000000000000000000d3023651b97848900d31642acb901cca0000000000000000000cd0636d0152aecc00cf034b1f044afc400d9fee297ce2941500d5afb1ad056fc5f00d9a952bd03f814e00d5601945bc73bdd00d944217206b2fc200d3f57edde99c86700d7afd137d8adb6700d3236c6f25ec88c00d5a28c505fcfb8800cf69d9813abd55d00cdfde933a9e4a2000c5c416febf781710000000000000000000d3e2b02bfdf4b9900d3e9a3577fb1f460000000000000000000d1fa8c80315429800d3113aa04e945d70000000000000000000cbe4070cb981c4100cdf0b7024588bda00d76c1521bd1431900d5aa7eed03596b700d73043ee850e86a00d55ba62b960cc7100d5d118aa622042f00d3ee6dc31366d5a00d5372887da5187000d31e552b4726a0a00d32e74311cc9fda00cf5e66ef5b1b89300cb63825a1d56caa00c56d8810623a726⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨489,81417,0xd1975cf4bc3a7d1000000000000000000000000000000000000cf86f9dcd76db0a000000000000000000000000000000000000c9b6eaa26c6ec6500d7ffe4a66258b3c00d3a61f56febdd0700d78d8317692125900d33fc0e399574af00d7165877e7dd3e600d19c9bae6fcb38000d54db989329b65500cfa2817927441bd00d314cf10f307a2800cb84cd867febf7200cb3432712f9550f00c1c2ad34eb1af89000000000000000000000000000000000000d18c9f98da8ecd9000000000000000000000000000000000000cf78bb0d202032d000000000000000000000000000000000000c9845f480da6e4500d56e7489e7d5aaa00d39d72020d0232e00d51dd9828cc0e7500d3389aaacf237e200d391a9d39f48ab600d191ce60e73580000d1e4395787d752800cf93f1236af66e900cf93c47ee15c2f700cb68af02e8f1a6300c7b20976ed95c4800c1692d7e6331f6c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨433,85643,0xd334a5a721c640600d1503ee9821b9c800d1c8905e06bd4b300cfde91568d842ee00d12b5ec43182c2700cf199e3c200812000cf4935341f1128200cbed8c9d22ca57400cbd9b59fac6ddfe00c7349abb55a625200c3eab9fb2f844af00bd2d518bb190ade⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,89467,0xcb4b311c9eb22e300cb55283e18c56f600cb5bb3c095d2b0f00c7ae3b1a4932b3f00c7f40594f4dba8200c90de4d437bad5e7abfe95bece1f240f00c321d6a875360d600c3815e8359c80b900d32e2e6c019ad6c00cde019645bbd9f300d1a61205a062c9000cd4397286ba9a2c00d1008a1cf75fa2b00cb6029440de6f4b00cdfa5dddfac1f2600c91a82c8db69cd100cb2fdcc4ea52e6500c3bbd5b32dad53c00c309d386a9d7ce400b9b7cbce60b935900cb4c0219bdbcaa200cb55f93b37cfeb500cb5c84bdb4dd2cf00c7afc03d624158a00c7f58ab80dea4cc00c90ea765c4422847abff290a9215504e00c32359a9923353600c382e18476c551800d1854896050400a00cde119af455cb1700d1118643921bf6600cd44466388efc7900cf4e39d4643f6ee00cb60fa412cf170a00cd4d3c85ebeaf7200c91b455a67f11f600c99952c9a5a20b800c3bd58b44aaa99b00c1624937f9bc02400b9bc359dd6a067b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨409,92295,0xc792e2c83ab375200c79e58a8ceb5d000000000000000000000c50f1643da57b1d00c5379c5c0af9d0e0000000000000000000bd9ec5bcef363f900bf90274c1767bd400cf87bdd40c8078a00cb33493c8a2c24500cf09483014b940d00c9913583a51289a00cd38ca637a72cca00c7a652370d696e500cb3175a1a2a344400c5529ac748bfbbe00c78ca3e8c171afe00c11949b0a44af9400bf732debfe3637400b725895b5118c660000000000000000000c7949c3f2355ade00c7a016f4ecf81a90000000000000000000c51043c4601e11300c538d975d2234fc0000000000000000000bd9c4004f5e54fa00bf912f3341081f000cdf9c4fceb8b12700cb34933c440d65600cd58a0064a666b800c992e199af6af5700cb9829debf354b400c7a813ce12b7d0c00c991c0c1a67fbe500c553e1c709f20bb00c708356f8d4db5e00c119f21e4edf64500bdf241c3a494fe200b715d9da3a0d623⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨462,93503,0xc3f188a2d3d41d7000000000000000000000000000000000000c16aaa4c085f819000000000000000000000000000000000000bb62ed23cbe416200cbe1ba252e462ed00c777da2e9398ab000cb429a5fc2d0f1c00c5e5bc0e3fc84cf00c9799b0afbdc2f200c3fc6f0976b354500c771a15b375476300c1958ce1bad9fdf00c3e83996c05bf6a00bd31c1f65792aad00bbcb028e1cd3e3800b350c3fc884925c000000000000000000000000000000000000c3fe1fb66706801000000000000000000000000000000000000c17586cd1064394000000000000000000000000000000000000bb75c9e5760ecc600cf115a6481160b600c780acce618c44800cd6e1e427d9031300c5f12170822c82200cbac8a3ccf253a500c504877e85e463400c9a37d270d2312e00c1a083ec5855d3200c7150a4daeff2f400bd3c5cecb8b3ca900bf04765f2c13ac100b3492ca1569f0df⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨969,93948,0xcb4a458a0ec397f00c3d95a742746cb000c9b822a27e1a9a500c330ba3ed4db4a800c7ff68acd92ce4f00c13d40eb47e369d00c5ec77a0d51907800bdeb75e45e477c000c33623eb870e73e00b946a847819c28c00bb239b4bfde16f300af89b554c559d4f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨591,99673,0xbd9248b2556641000bd9f0c222d4611900bda76e17b44948300b9ec64ee04db65300bb1c0c5e3cca8a900bb319d8af3afbc600b34fa2b553c0afe00b554e14457423f300b5be6b064e10bd600c709d6a9a5a73da00c16c46e054f861800c54d83a17fa932000bfb85a36784e47600c36ba33df743c5e00bdad241ec23a53700c146a56fa57a1ee00bb3f4d150de592500bd7b411a0d00ea200b5ff021dffa4da500b583c08f545350f00ad24e0bee095ef7⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨316,100792,0xb9f10cd02f403c100b9ff38d13a3a19e0000000000000000000b74325cf71f920800b7702290dfb22c20000000000000000000b1062318a5746e700b1db475a62631f200c34aecc7a67a63200bdbcf8499ac056400c19b5d449ad10d800bd0af0e60028c3b00bfbfa63bf2446d200bb048ba2f5e5e5700bd99ea28051ebe900b78e11cea65271200bb0264e5e28319200b3494e926531ad100b301d3d764d256100a96397334d0fa6b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨372,100944,0xb73d09c4bb47e5a000000000000000000000000000000000000b3bd477a628d7a9000000000000000000000000000000000000adb94d0923c339700bf9a951dd0c82c500bb11c5b53523f8f00bdfe9c3c066f7a000b949296c3132ae300bd17481867f86cb00b743c4bb314851700bb024ce6b28be9700b3ee047371d8d8800b74875e1553f88400af6d9973877a34a00af38d0871093dee00a58da80469b42e2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨447,101163,0xbd02b06db7c2a1700b7559a9e39f9ca500bb40c513225456c00b5995100acf226900b95cc1dd379711700b38ec60a6866d8600b73c937bf515b0a00b122dab841a1f5f00b37cec1205df35400ab6a64ce296bf7900ab634c736a70f4900a18d0dbf1772302⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,102275,0xafc05fc6b54477900afce7c32e13010300afd7c0bc0b9fb1c00ad0b87e2122491600ad34a8cf0c69bf600ad4c180c082d3827aa5561866d4975a000a763f41d024b4ee00a7d42297967831000b9477d118ee562400b3a9ebe9cbc917600b7908c13990199400b1f630bfbdc8c4600b5aa3638df0291300afde1120971817100b375ad4faa5b5cc00ad5af6f2cd8d63600afa5fc2f7fb9e7300a90c65452503d3400a7a43c89c8fe299009f268d63626296f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨280,103165,0xad1515f1b9931e700ad1cf62d415d19e0000000000000000000a95f78f4fa9beb300a9905b3f82337620000000000000000000a31bd159fe7c86000a3f7e34fab67c7700b593f2970f21e9d00b103d589f42200400b3eaab69430b64200af30a012c4c78d700b304d5a3638511600ad227212607056f00afd2543f5f76c4b00a9b0e23d1922b8900ad1e560da07cbcd00a55cc7b4dc7c37d00a51e35ca2a6e5c7009b7e64c54913565⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨342,103239,0xa961b8931733ce6000000000000000000000000000000000000a5e5fd0de7a8d890000000000000000000000000000000000009fe39e62bf05b2e00b1f44c74328109d00ad3f8bac469632000b13032669aa275e00ab77a61a467fb5100af4555521fd0f0c00a969371077c40ea00ad262394c7fcb8a00a70d7b8c4f0ae5000a96dfd98d68f10c00a188b5e063ac5cf00a1625ec340757060097b3d1ae2a0f51f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103377,0xaf3accf3791b88d00a98e9c14d93763900ad7e0f2aee6a41400a7d37ffe4d9f26100ab96b3421c097ee00a5be13bdf952a1300a969cf0c877efe600a33f6fc4d04ff8d00a5ac823a1ac6b36009d8fd3b66dcd894009d976495ebd654600939bd47c7288dc7⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104054,0xa1fd1e2e063b5e000a3061d685bc2bb900a30b284629fa521009f32e5364bdcb2a009f5e7677547856d009f7717a1914782400978083150e4f3b40099a69ec882d7a56009b0d04b41ae35fd00ab887805110403300a5efa70cfd3123700a9d80992907dc3000a51f6320cb6f53f00a7ef086e40ad46100a30e7f205260a3b00a5ad0c5914fb6c2009f86921eea82b6b00a1e53669273570e009b319e9bd4eb1130099beee42b0bcbaa0091325cdda133148⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104304,0x9f3047695d717e8009f38e5bd48d8c9500000000000000000009b7e211ebb1e2fa009bb339096b7d531000000000000000000093db67341247fc30097034d398e92c2f00a7cef81b2fbc50c00a3239409a1bf6e800a715bbefbe4948700a151b4a309c88bb00a524070a46e0234009f3ece6f13d433000a30243d1997342c009bd5fbd79ed99c0009f38b32ffa3668500976ca2ce42cffc200959207e85bbf1ce008927ca4f7e95501⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104120,0x9b65136203e463a00000000000000000000000000000000000097d3861f903bdab00000000000000000000000000000000000091066601f8600fa00a5085d9ac598a21009f4cd9e4e5960ae00a33dd7a38226fc0009d829896395aa1a00a14f14a12eeaf38009b6d0bfdf9a3370009f284c547528df30099064812f657d40009b5bfc3ef59c15500933bf3a79cc7e1f008da758eb7b4c0cf00819208efd56b870⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104487,0xa12c82283796cf7009b79c6131fae8bb009f66c1cd36fe6f10099b2934290d06db009d73835d2e6010e00978ed217589063b009b397632a221d8c00950268981785fe700973f539269a5ca9008d347219349f7c400857478481faefad00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106430,0x9364e9d54887de20093775a651eab0fa009381cb3143a3b37008f2eae4023d3ec5008f86b957841a33d008fb211c254e7e9d00837d20dd973d2d10087d21010e66cc6700893f0384d0d5ed3009d498a4480b562900979b13bf04f3c17009b7f790add6eedd0095c9f7697db159f009979d222916b673009388e861e46d25d009721985cc86fffb008fcd73f0e2590de0091cad55118c012b008971d8916cd1dbe0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109115,0x8f53e5e6279da1b008f64366b6c5003500000000000000000008b18b8278cd8449008b6d2783b03782b00000000000000000007f1f15018cd432b0083e096e001f003c00994fb805f8624a100939e5f18fc211ea00977c1174844da120091bfa70d6164598009569cb39f0279d0008f6f09562cede3700930e906a35f2ef7008ba131701fed8ad008dd228f09fab6c700857d5fa4d40bd830000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111010,0x8b44f9ce185f89000000000000000000000000000000000000087267bf728541a90000000000000000000000000000000000007b2807b11c4c0ef009543abd5f66d6a7008f8c8d789ab2ee2009368273537c2fc5008da4b1642c619e4009150afd8e39e00d008b5180cbed4f29f008df2d2a5be3997a00877279ddaa3c5e60089bd55419c2b51200811f444b166af610000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112280,0x912dba861be248b008b6fd94e51382e5008f4b84882a84c60008980b3988c54bb9008d3026d085cadfc00872c2bcbe50ce2d0089b2dcb2d1a2f3000832522d5e055d050085617e03688003f007761e5a9ee3bc4a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 46544226057558619423128369271407883675525074394077178687359120925

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
