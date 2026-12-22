import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K0N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,31,32⟩
def factors := Factors.ofNum 5144 9337 5790

private def p32 : Recipe := ⟨0,65537,0xd16e8dc9d2849cb00d1253e3b0ed07d600d36e8dc9d2849cb00d3253e3b0ed07d600d56e8dc9d2849cb00d5253e3b0ed07d600d76e8dc9d2849cb00d7253e3b0ed07d600d96e8dc9d2849cb00d9253e3b0ed07d600db6e8dc9d2849cb00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨441,65538,0xd7a8f570a92924900d7aa417eb9c9d6600d7ab1b94471f3d900d7de1aadef6532400d7e878875a2909e00d7ee60a7e4e54ec00d7254c6fe8fb51b00d778ec84eee482c00d7a64fc7af35b7200db16829d6cddc2b00d70cc3e6348870400db665ac201c2f4700d75890fe5c4a81700dbc2ac886654d5900d7abb02893e6ba500dd0fea5799e3d5c00d7f220328e3487a00dd2773d8f3ca6b700d7c216dd428f69900dba093262234a8a00cfb6ebeac6b1c0600d7a9da489596d4900d7ab2656a63786400d7ac006c338ced800d7df372dd2a870800d7e995073d6c48200d7ef7d27c8288cf00d72693a1b63d58e00d77a33b6bc2689f00d7a796f97c77be300d95ae15617cafa700d70d48ad36b1a9300d9beae3b66b1d8e00d7594180895fc0d00db19247cf312b6200d7ac950080546a400db53823dfbc763600d7f33cb27177c5e00db6ed1234fe8fde00d7c35e0f0fd170b00d9de71b343ec64600cfcaac2cf114f0f⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨588,65538,0xd79f1bd3534dbc700d7a1b06e65bdb3c0000000000000000000d73f26cc18f7c9600d74a767c8c6813a0000000000000000000d3285ffe883af8a00d3d14de6af90a0a00dbe52917e54109600d7b74d484fe0bd200dbf2e60eb95cfa400d7bf289cbabe5f800dbe5a6ff3cd04dd00d7a373e3452ee9200dbac309d3312dd400d751bc4d527c76900db20c64717d7e2500d525c8ac647e24600d3e8aa6542fffb000cb9d915bf6738950000000000000000000d7a10849aa7221d00d7a39e376cd017b0000000000000000000d740c3a3fc3a07a00d74c19082d938510000000000000000000d32aecb9b52cd3d00d3d43f69eb818c800db323de5ea00eef00d7b924eb5b1a5c700db3b9126b1fdb9a00d7c11cad24bb35d00db33dfddfe634b000d7a562930b0fc9700db1051214ea3a7200d7536277406965200d96f1d01981004f00d5276044ef5637d00d3276aba9f23a5900cb50ec0a7dd4bfb⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨320,71948,0xd5d22234303acb5000000000000000000000000000000000000d5116e930de4207000000000000000000000000000000000000cf9e733d6c354b800db9dc92fc727ac600d7655000665b92900db6d1cf7feb88a400d7355a54a2780fa00db2781df51d233900d5d5ea8823a21b800d99ecabe625805a00d51d9c4c55d922200d79af9beea63a8100d14a7591bbe707b00cfe3670d5b144b300c71e3dfbd388561000000000000000000000000000000000000d5d4d7f47ca0937000000000000000000000000000000000000d5126af9865ae93000000000000000000000000000000000000cf945791beca3fa00db07a924c5a743400d76794ae6d8a7c500d9d2fc36eb2921900d7374a701db7c0300d97b3d75c1b64db00d5d8a46cd182fbe00d90b81df9e5b8c200d51ea53f297aa3800d709d0ecfb8f1c600d145de1c8b2af8f00cf2afc5a5fbecfc00c704ab700026256⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨440,79432,0xd9249c6d35209d500d57df181657796400d7d2b267b1cebbe00d527136d640829400d74da83e668f4e800d380fb52f52dc1300d59372148f8dff200d17e68b614509b100d342bfd26f5fe7600cd1dff52f9f058400c9e9e1fe3bf9bb300c19f20aa2e2253d⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨527,85330,0xcfe7e31f059407000cff5829b076b0d900cffe7515e9103d400cd54294d1fe9a0c00cd8a3c812e6382a00cda90c2c4b191e63cc524cad40de66ff00c7d06bef431258f00c940be4a12277b000d78297371b3fb1100d3390732df2c71e00d71b92197621d6300d1bca07e1977f6400d56d2bb73c8910a00d10246c981d727000d38084dda1d4ab000cdbc996790c4faa00cff2bac080e856d00c976ed0b053a45000c73165cc29330b100bdc752f0512dbef00cfe89ccc6395bb700cff63c48656cc1f00cfff2ec34711f1b00cd54e756ba2586700cd8afa8ac89f68500cda9ca35e5550413cc52a2aaf1c23a1a00c7d22056e4b0e4400c941987de2f6c0a00d5f284d5f23390a00d33968bfd7693f100d56fc05c3cea96100d1bd300eb21621a00d3dbe5dc1dbad1900d102a3a030d801300d1f9cc5f299693c00cdbd57712b00e0500cf4e9659be8c31700c977c73ed6098a900c591cb830dc03db00bdc9d2fb97d48d9⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨624,89606,0xcd2e6ebfb2b398a00cd36ac1bc0ee7a70000000000000000000c9a184f8f1e85be00c9e0dcc772871850000000000000000000c1abadeec98da7400c516e6b113ab67200d50ebe86214f76000cfadfe1b7c5ff9a00d379d29e6ac049400cf21c0edad6d98200d1ccb6b6f2d338100cd3c6667709e20c00cfd11dc32aea7ef00cb05850a8795cac00cd34aa2f9faefb100c5a6906a45d166f00c35e3791990d70100b9fc4d9559f90c70000000000000000000cd2f4f63a2adbb000cd378ee54b39cd70000000000000000000c9a2fbc36ddba3200c9e262ce3189d5b0000000000000000000c1b08e6ea097f9d00c5181293a0d852400d35e564cfa879ba00cfaf18182ce465000d1ebd27f1aab67200cf2284fa7af8f6400d12d2c75780c4f500cd3d4aa76bbbaae00cf325ebc073d62c00cb064ce362c97a900cb9b91c9d4750a200c5a7e56ee675f0800c1d2a5c22c2858400b9fb8feae2d2175⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨663,92003,0xc96eecda0cf67aa000000000000000000000000000000000000c706afaf3b612a6000000000000000000000000000000000000bf5220001573d7d00d157a8b1c1148f200cd0df9baedf57c400cfd33858ce9419600cb62362f247ccdf00cf1511cfe7e43ad00c976f690da977fb00cd105534077d2f600c7280b89986862900c95caaebf0cb19700c17f42a45e332df00bf809fece5c48b100b5cb43e7cec9faf000000000000000000000000000000000000c9707145502f25f000000000000000000000000000000000000c707dbd9a1bfc9a000000000000000000000000000000000000bf54e44d0df02fe00cfbd8509f95bc3a00cd0f07d7579d4df00cf30ae4fe0205c500cb639e4a80c89f800cd6ad803fae686c00c9787f6078d6ec800cb6730473a0ccfa00c72946b4a57dbc600c7d10b383cb6ef200c180d1d21d47d4500bf019295a0c2f3900b5ca75ead825b5f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨722,93604,0xcd0bf284cdea9fb00c943b5441bd481700cb67961c334319300c79fa485b01b21800c9a09d83c5b253b00c5a7fe6f8fff80a00c7899ae7de5681b00c3315a9d7462a6900c3c961f46192fac00bd033cecce53de000b9e0670f8ad386200b13112a735d9a68⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨524,95572,0xc19b830e4253f2100c1aa83f1d26889000c1b45e87d5579a900bdba12bbc651acf00bf08372d70f631100bf20d17cf2262733cb53bc299df1e49b00b7b82f10e7598a200b92c5743f77be0600c9da5a6d11494f000c56ecef5b825f0700c9343fe54359a6300c3c8d3c7c299ccf00c75502e77678ab500c1bb1526caece1b00c529d77e7e7117e00bf306e2b8c2455000c12164d3f8f570000b95d7433645b64400b72868dd13ac06f00ad95105f79cb40c00c1a1e9fd2fb1b4f00c1b0eae0bfc64bd00c1bac576c2b55d700bdc4a2eb0671a6800bf0d7f4511062dc00bf26199492362403cb56ce34407a794d00b7c7bef9445c05f00b9341f3825fd1e500cd1e38bfff8633e00c57351734174fc600cb73fddbbbf700000c3cea4cef40fc6200c99b873133883f400c1c17c15b84aa4900c7676e7e36b69ac00bf35b6432c3451d00c35d3c9d8e40b0d00b9653c2792dca2300b965b40c4aed69a00adaae888b833bb1⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨774,97303,0xbdacb2a03eaa61d00bdbbf00662318b40000000000000000000b9da78282a1e99600bb1bc246e439a000000000000000000000b1ca0512ff50b3500b50f78459af355400c5fd58840b30adc00c186e665165e39300c545258beb9ebc700bfdde392e0ed52a00c361ad2ae38dd4100bdc69258c14340b00c135c0bb2252f5300bb3add2b12ed9f000bd4ea58f13bb41d00b593808c03fb2ca00b35818d474be85200a9d9ef60fb75e2c0000000000000000000bdbb19907ad36c900bdca7cdd129f4fe0000000000000000000b9f267c08f8722b00bb282678f2d6e3f000000000000000003cb3317bd77dfe81c00b5272488d1c390000c9335600eca087700c19133982b466a600c78861ff8aa7dfa00bfeb45a3af03bfd00c5aacfe9f1fbf8300bdd53901a94165600c375ce45d4bbfce00bb478626324d9cb00bf93d8eb59dfcad00b5aca44f868da2e00b59f4076e3a2aad00ab1e9aad82ba726⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨901,97986,0xb9ca6eb4f85cbd0000000000000000000000000000000000000b7184f5a9a7d9c4000000000000000000000000000000000000af654023e8c5fe500c309d34747f6aa000bd96cde6ccf479200c1518f5667fdf6b00bbef27d47e77faa00bf6ebd0e9e8a67700b9d73d8e2acd6c100bd4470eb282d4c800b745c7e7911635100b96cc813e82a15600b1794f6dd2c8b5200af7b9e0945c9cc600a5bcbdfacb33cc9000000000000000000000000000000000000b9e3d4af0a16d70000000000000000000000000000000000000b72e6a227877717000000000000000000000000000000000000afda37e57f34ab800c540cb67d5683ba00bda877811dc8e1900c3975cea561f0af00bd032c899f4f40400c1ba9346d47326400b9f0ecaccb8a18d00bf878804c8cc2a600b75ccc5ffa8b8af00bbb836b385fc49100b1aa91e69087eb800b1ca1e0750a837200a721463b4e11775⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1117,98169,0xc14c850649744f600b9c0b1644764d5800bfa564320e2f50000b912043df7d241900bdc7f9d27d85e4500b706046d4a3361100bb8db299a2e186600b361cf55ef0a91000b7a8dceebdeba4800ad69cfd0f1ef4d200adaad37de7dfe6b00a1ee8380b67884c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨670,116936,0xb3c4a13bb3107a200b3d6fe9c61b676700b3e30e575be0b0700af9dab89f16cd6b00afec93f654fd23800b10cc4f1a6879d03ca71d97183bf6e3e00a97ecdac90c5fe800ab05bb0fdc5f0da00bf05b20f699280200b9353caa4bd2b9600bd162e3f1f2b17600b739f18972a7b6700b9f3f446f40496600b3eb45fdc418a7b00b7679a74d3e4ef200b11b08d6455776800b3347b4386c7f0200ab30c5cc256999d00a9287d2803b02ee009f27d346c4fc14d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨304,114812,0xafcbd54a4a9398100afdd4e5f81f199d0000000000000000000abc23c9df1fcea100ad0c04eac9c7aa90000000000000000000a383a182707598100a5cb8f2b9a6a87600b9f2b5ea58313d500b52456887974e3d00b90e1e9d871322200b32f0969ffc1aa300b5f2d61bc732bd700afe984971547c2700b3789ca69ca60ff00ad28b03ec4cc84600af6b38f71adecb900a759360d52a3d6900a53fb82ea31e3c7009b46b83e0f0e657⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨332,113346,0xabeb9779bbaca30000000000000000000000000000000000000a90abc7689e7113000000000000000000000000000000000000a122b6bd2c3c48900b5ef1c5bfa075d000b121bbfde2a903300b510225667fc9a400af317d312fe99e500b300aa4c8c6e2e500abf9c6ff98cabf000af8df9b0c66772900a934fd41330691b00ab8cb2cfc94a73700a3398a894257df200a1593b276b8833d0097281a3b66e34ed⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨365,112666,0xb1fe8b3fcdacc5c00ad292c6e774405c00b11a172fd9ea8f000ab3aec71bae769800af0ab36ac5c6dc500a90440f8b18038600ab97b1e495d2c3c00a52bd36f79031bf00a77c45a600e5791009dafe7425bb3ff4009d3e492667274ce0091a19875e3d5cfa⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨330,113479,0xa3dda5c8869196500a3f010f9372e96b00a3fc29c68a9d69c009fad39ae96c5d8300a10102895bf04fc00a1192ad2ffeccec3c95f9ff30b04773200996a28f2beefb480099efdbd3858f5e300af0ac071cb6a17c00a932e732c8bd3e600ad23811cc5b07b000a74088744f0830000ab0d648efed758c00a50233cd931885f00a788c6ed8f282e500a1287f26c29ceab00a3423a071175f33009b20d77af09ec7200990dd55e3e36029008f0e9d3cd3a424e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,114541,0x9fe679aae6d0789009ff88c1fe1701a200000000000000000009bc7aab9bd88322009d11523a19de65300000000000000000009371cc9b979e1230095b820363b3121900ab1118bb5df692500a5367fc0086d79c00a92801ab65c26ed00a341e1676d059ea00a7109d9f448a23b00a10295886821e5000a394c6f1199239f009d2fbd69a8bc32a009f738859dccd8290097499f69275c56d00953db3b6a7edd6e008b37252e6050825⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨296,114823,0x9d013647b2078bf000000000000000000000000000000000000990af5a96382d93000000000000000000000000000000000000911b0071a58ca5600a71727c902fa09300a13afd261760ce000a52e675aef37760009f46e42aa43a7da00a317e4d85821868009d08a23b638dbc0009fa5ebc59c7b20a0099373547434568b009b934b7e625114f00932ee94f88a1b8800915d712ba1e19c3008720d74b476c78f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨320,114965,0xa320934f4a13842009d432a90cfe3e9200a13829e2313ae5e009b4ee33d3d1c181009f2003de57ea57900990d61271ebfbab009babc8d0646fd2b00952bbbcbe6e94950097832b0e740013d008da98890513bc17008d482a7abaf08a00081a27e8b74a3b9d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨269,116001,0x93eb6ae637fea260093fe7b6d0d4c2b600950580687d343af008fb0a97c10c4425009102b7185e218fb00911add7a6cd74383c8705996d102483b00896b2f136f8da490089eee9291e76440009f2b5a522837bf900994b712dcbe0995009d3fe3a25a10bdf00975248f331e591d009b20a487093d4e6009509c4504b04d0700979aadbd21b5a2d00912a3098c86c2f800934ae87263a6382008b1fc3adb5e0b2700891efe44f29428e007f1c8ee24b0e3d1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨218,116929,0x8ff501a3e27b370009103d25837750ae00000000000000000008bcf482e97aecb3008d1541fe1193b81000000000000000000083863ab8b86cd460085c0613709a8d0b009b2fe060408590600954d27d1fc16458009942b13a97a156a00935252363cb8d300097232a64b8dd93f00910a547456adb1a0093a8378065a5dcb008d33c2051e37ba6008f8060a69aef5a100874cbbd884b464100855955ce4f42f71007b4bf37930e11d1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨244,116946,0x8d0a103432ab27b0000000000000000000000000000000000008911b6eb1917b8c000000000000000000000000000000000000812d228592b5bd80097350d98a8cbeff0091510bdc9030050009548daa790d5d77008f57a3c4bb0ed1d00932b37f25a6c60d008d11b62dc4e0932008fbc67eae785b4500893e3fd77d78466008ba514d09c99643008337d59a48b4a3000817ed239b79467d0077388b9a62dfa1a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116828,0x933f0acf6b81c3e008d5a1084014ba5c009153cccf5df06b4008b6137b9b5faad4008f3517807872c8c0089187d99417c64f008bc5ed4fecadfe7008536391ee0a95990087997c24904af82007dc6669abe4903d007d5e27282db5a870071c39088d4499f1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117406,0x83fd32895e32f6a00850819d7d7fc02800850e7138a6da870007fc103900c16d8200810ad157ee4e2cc008122bca63e875ea00758f8c4b8482db2007969b1c80e8bfdd0079ecdd53fd6fe5b008f43fb8be513aed00895e21b4f507554008d55b1ccf458290008760bad510abf05008b30e014131b59b008512a445ed8e6070087ad9d7a2f41cf1008131c4d9753f71a008358821ba09fd73007b2007802726cdb00774f30505d9db3c0067eb95aa0384abb⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117987,0x7ff07b6c58ef0450081019d3774529be00000000000000000007bbc5ab94ad8a65007d0c218bc837fb0000000000000000000071348eac989948b00756a8417c7bc94b008b39fd0a0aead950085522a436c86208008949bc65d8bdc6d00835382579999483008726247e34bbf4e00810813212008d400083a60b5b36d1c45007d2a5d6a3fb555e007f70ed259c3b9290077223ade1f8d6cb006d9fb9af475e38a005f65e920835f660⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117993,0x7bf01b5a735e42300000000000000000000000000000000000077db05ab95d74ba0000000000000000000000000000000000006d30619230e919200872ed0779e51e440081461caa3392c7e00853e3d5054cb968007f47e62fb06a85f00831cae1460d04ec007bfeff05f63cc1e007f9a56f31b73d0d007919ad391b4d501007b67d1ade4df67d0071a5b96c606ab04006379f4588ddd7d600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118248,0x832372ddf78f7d0007d39946b15bdff700813105f7797bfd6007b396e0aaafe69c007f0d99e811c1bb80077ddf9b6ae5a7f3007b7649ade9cb45b0073d7914d643f11f00771fc0c0e9bd0eb006961bf0cbe4f1b80000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119994,0x736babcf21b5119007381c54552557f500738e488b3fda476006dc01d8b7812d58006f306478404ed76006f57f1591e8e3a8005fb51a8af65f62f00650b418de9c3c8900656dddced5f1aad007f11bc5727564da007924a7c2d12b155007d1862bff57043800771c66cd3188dee0079d905e3e0ba6dd007396cf30752fd08007728ba6691d79f3006f70edc22e82e3000713d254e1c315e40065a82a0c7e28e750000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122668,0x6f2bb485f39d037006f3d95ce2560677000000000000000000069465f8e7291bcc0069d7bdbf4f955e200000000000000000005b493eb9f974512006113960b6af56e80079e3cb814c3fd450075002169c7ac17f0077e358d84109eff0071e3ba429d7351e00758a10435f6c2f9006f496aee7698d270071df0a781ac0fb5006b189987cd379b4006d1174cfbaddc5d0061b5628a8a16eb90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124982,0x69ebaa20ee5df6b000000000000000000000000000000000000651c0cbb5310cb3000000000000000000000000000000000000575381d6d02ccfc007595b4b2433bb21006faa087d7ce307600738d3ce0f726ad4006d894f36d9efc2a00713b94795d8758c006b02444e64b3793006d76846ee648b600065969766676aa100067c5bd840d5c81a005d4974f56b6edbf0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126993,0x71462a060be76ca006b5411953e8134e006f399d66cd7a36f00693360d2a7ca70f006be4e8ca84bb1470065832783a26880b0069139315739d280005ffd3fb8efc7fc5006346aea32ce7108005395df7fd4bde460000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 553553182810827378552192166590410270879863918807181644411745

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K0N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
