import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,40,29⟩
def factors := Factors.ofNum 5109 9152 5740

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d51f6ed0d9a1c76000000000000000000000000000000000000d71f6ed0d9a1c76000000000000000000000000000000000000d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨394,65538,0xd7419756b84100f00d71bdfcb389a40800d7ad33706b66e8300d77af2ccfbfe63e00d91de746723c3b900d7f646d3bd52d6f00d97b27bc7491b0100d947db257d054d400d9e91c3e164264700d985cab0f9a81a500d9da4c547dd597800d313704db2bd110⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨297,65538,0xd9385a6eb23ae0900d93a932ff4b48ec00d93c08bab2dd33400d9025062f7daadf00d90de77ba70e58300d914821815a7d3900d32f1fdafc3be2000d575e1141ca4cff00d5ee8ac165d39bf00dd3ec01920c1c9f00d924d2435abf34a00dd5909f32bed19c00d93abc45ce8cfb600dd65acdbbd0938e00d93d07388ee00f000dd54c2ae974c47100d918b2e52e5441b00dbfcf6070e3453c00d71c31bf55bc67a00d71d232f63263ca00cd80507014a045e00d93915c36b3191c00d93b4e84adab3ff00d93cc40f6bd3e4800d9030491bb1d5f500d90e9baa6a5109900d9153646d8ea84e00d3336b17036873600d57806b2203b18900d5f0b05f6969e4a00db89409c95debfa00d92573460a4502800dbaa4f363fd2d3400d93b6df8a9e3fa300dbbab110b08717200d93dc28d47d6c0400dba6f524209d77d00d9196713f196f3200db3bc0998fbd3ae00d71d448e57878c100d54ed455874153f00cd860875f4cade5⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨284,69595,0xd78ed37bdaa457b00d792dc8885b21a00000000000000000000d5e13f81b142f6200d5fdb053ce47b940000000000000000000cff6518c7ff48d300d1fac4f3cf6a05d00dd42ca7ae2781b200d919fd7f628926000dd2759302dca51400d7fb77dba0077d600dbf39cf4ee551a500d795a11b05e147100db724bf736ed47b00d708149b856e45d00d98d7a336cee6fc00d364b1e9e6ff68c00d304a36fdbb4a8d00c99bcc5a43388cc0000000000000000000d7908be7831ea2600d794971ead9e4530000000000000000000d5e2dfbd1f98f9200d5ff5f013dd0a700000000000000000000cfeeeeef20d940200d1f7bcefbc7553200db924c291d35e3f00d91b3eb6e204acf00db714b300ee7c0a00d7fdb9d1ed4879600db395981553b7dc00d7975d2af45f05600d9d2ab98434b39d00d708f0878cb526e00d7f650487d0fe7a00d36361b5a92cc6800d1411d1a64fbd3700c9730a3356825b1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨268,77431,0xd56d79cec0cb39d000000000000000000000000000000000000d3776b5ea927bbe000000000000000000000000000000000000cdb4f2ef952378f00db9203cc392561900d7521b68286b1b600db484baac03ba3200d70db55a278548d00d9e560caecad13d00d5716b4673c044300d93333296f7bb9a00d38ddec7bdf08bc00d70c89be932aa2200cf8258c88ddea9500cf2d6f2b79635ed00c59dad17829b011000000000000000000000000000000000000d56e8ceca4fde9c000000000000000000000000000000000000d376966c95731c4000000000000000000000000000000000000cda240f8270649700d9f8b0bcd6a9c8d00d753fbe2da99db700d99def12f4d7d1b00d70efd9f45f7ef700d9331e0ce3846fa00d572824aa3fb57100d786fbb707c07ee00d38d199b9132d3b00d55783617db82c800cf79063459ae1b600cd79f8bcb13b12a00c573c1fa7104ba5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨412,83299,0xd7d3cd0f30ab48200d53020f6f817ed100d7637df66adb26100d3bdefa65efb5cf00d5e05392bfbd22d00d31009ad34f868800d51057fe998ba9b00cff14bf7ff74c4c00d1938586c75d67300cb499c3f1765d8700c97fbf8fcececf200c13f47d4706ac75⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨467,87989,0xcf4531a27ce5d4800cf4ed1faa77d02c00cf55247d72dc5d100cbaeaddb031929200cbf4fffe528709200cd0e88aeda6b7b74ec3b73e954016b6700c7218b526c6ad1500c78793d323b557100d71ae947887662700d1c4a30fe026fcf00d591f5e7eadf9a200d136a6af9ee2edd00d3f24130959c40000cf59732bb1bd8c600d1f63fa5e395fda00cd1b3f29d71112800cf347c8b95ccf3300c7c605ca34a44c900c5e32850606663a00bd72786b869060f00cf47fb52addee0300cf519baad8760e700cf57ee2da3d568b00cbb40f0986544af00cbfa612cd5c22af00cd1139461c090c84ec3d99290dd254b400c7272fc07beec0a00c78d3841333946800d7035f8b1e2845d00d1c7dac5086bb7a00d572b8cc4e4871700d138ea906c8907d00d3cdde8004bf30c00cf5c3cdbe2b698100d1d6325e370daa800cd1defc118aea3800cf27369e9c7c27100c7cbaa3844283bf00c5c56fd3870123600bd82e873e29e63c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨538,91391,0xcb8a2ebe9ea99f500cb9560018c2db340000000000000000000c9095853e752df800c9321044f916eee0000000000000000000c150f357d94d53300c372ff804778e5000d375debb3a18b6b00cf2688a9b57887600d1ff46e6ad5b82500cd8478e882a8d3400d1307d07d029a7800cb9d295c59e4ec900cf2bf803b6ecca500c94d30ce303f87b00cb85f8ede37a39500c50e59c86408ca200c321e138f30468700b9a87029fb8201a0000000000000000000cb913559dc888f300cb9c771dcf676f40000000000000000000c90fb5a6f3038ec00c938a4cc6941fc30000000000000000000c16f38a5d1458eb00c3817134256a54100d357af23264ef2c00cf2af2bbb249ba000d1d8e414388937900cd8a8abbbad1f7900d11ae1446b1d7bf00cba44bb7179a98c00cf18dcc46f62b8000c953e85d894045a00cb71c2bd1b80be600c5161ac72fded1d00c312c234c320eb900b9b96fbca80897c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨576,93080,0xc7ddf256c89e80d000000000000000000000000000000000000c5562cea2cb4f5a000000000000000000000000000000000000bf11b561378e20500cfcc89096100f7600cb68159296eda7300cf35899eda2df1300c9d2ef07c4b3b6900cd6aedf55548a4500c7e89a615bdf05300cb61f4d0ba0722100c580e881b2946fc00c7c8f9b0a7af54100c10afc13140304c00bf4967ceb5e4deb00b5b0ea53f61ba3b000000000000000000000000000000000000c7eb70cf66e3303000000000000000000000000000000000000c56282036238fe6000000000000000000000000000000000000bf2b76d11a9c2d400cfa7e71e277d44000cb70b3689804e2300cf1ea563fa1903000c9deae50fde93ce00cd51714fec1729a00c7f63bbe8eb2c6800cb4b650271bbf9c00c58db820da4da5b00c7b0710bb7f99ec00c118e62c1c1766d00bf39d2a6328712e00b5c990aeed54ea2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨788,94029,0xcfbbcc0bd2ade1a00c7c1f4b2fa1be4600cf26f2c7b594d4600c720cda002942c000cd541eafea265a300c5295424ab3405b00cb4185bee332fe600c1bc9dfc6c87ebd00c77f79d481d18d800bbefb7dd5b0a31f00bf0a222c40f72ee00b1a781bd7cf80ac⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1060,95050,0xc132e3f21f9787800c13d69656346d0000c14452608bbc6df00bd6dead9ad1a3c900bdacc9fc88f6b6c00bdd09cc685408884eb5b61c77c3de81100b7cdbcf294f733300b93398780094b7900c950cd7f04cb58d00c5051582185089000c7b9dab18d4550500c34927396b12be600c5f2ca522d7f9e200c1490792750bf8600c3c78c23bf17a7b00bde7583ab4fc63000bffada4cd425a0d00b9628d887c8e6d600b7aa9e903328c1900af437152f13fb4000c132e3f21f9787800c13d69656346d0000c14452608bbc6df00bd6dead9ad1a3c900bdacc9fc88f6b6c00bdd09cc685408884eb5b61c77c3de81100b7cdbcf294f733300b93398780094b7900c950cd7f04cb58d00c5051582185089000c7b9dab18d4550500c34927396b12be600c5f2ca522d7f9e200c1490792750bf8600c3c78c23bf17a7b00bde7583ab4fc63000bffada4cd425a0d00b9628d887c8e6d600b7aa9e903328c1900af437152f13fb40⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨486,95851,0xbd5aae991afddf500bd65cae7949bac30000000000000000000b9b424c80a885e100b9fb6b678bcf60d0000000000000000000b32f79e11f0bf5000b52b1f73e17459f00c57abbca48ef8dd00c12487d273f2caa00c3ed2c7b734762a00bf6e4e0704441ec00c31593401b1284700bd6d89d1dea42b900c1022d676f812e900bb1579f5e5706b800bd3ca2fde57338a00b5ad366743ad4fe00b3f2e71233e4a5c00ab68b532ad16fdf0000000000000000000bd5aae991afddf500bd65cae7949bac30000000000000000000b9b424c80a885e100b9fb6b678bcf60d0000000000000000000b32f79e11f0bf5000b52b1f73e17459f00c57abbca48ef8dd00c12487d273f2caa00c3ed2c7b734762a00bf6e4e0704441ec00c31593401b1284700bd6d89d1dea42b900c1022d676f812e900bb1579f5e5706b800bd3ca2fde57338a00b5ad366743ad4fe00b3f2e71233e4a5c00ab68b532ad16fdf⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨557,95826,0xb993f293f621622000000000000000000000000000000000000b715ef15b13e21d000000000000000000000000000000000000afdad60d93d95d100c1a74e6f8b16b4b00bd46fd9db5f2a1e00c1142dc7c18e77000bb9ae8e83c4a58d00bf3904616a6bdc200b99dd2b6b5d9e1100bd273f8fc42c55e00b73a9d39c0a9d0f00b97211b46f6ffb700b1b0501a6a66ffc00b11314dcbb1867e00a76b5ec3a364154000000000000000000000000000000000000b993f293f621622000000000000000000000000000000000000b715ef15b13e21d000000000000000000000000000000000000afdad60d93d95d100c1a74e6f8b16b4b00bd46fd9db5f2a1e00c1142dc7c18e77000bb9ae8e83c4a58d00bf3904616a6bdc200b99dd2b6b5d9e1100bd273f8fc42c55e00b73a9d39c0a9d0f00b97211b46f6ffb700b1b0501a6a66ffc00b11314dcbb1867e00a76b5ec3a364154⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨705,95670,0xbddbfc8e7cfb98800b96feffceaa8bc400bd36dccefe92aa800b7cea229a0d050b00bb5f9c1524650cf00b5cf2882f42e7a600b946a84f967d26300b34f6b07f0d299b00b582bf8b4e8c49b00ad6f4c8bd3bb9a700ad11ee5cc5d73db00a334cb6eb25945c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨383,113442,0xb39e6c71f64acf700b3ae536dece0b0e00b3b8c522a9827a000af92820846766c200afdc4cae20338c400b1032c28243615c4ea740b71b2d2498f00a993389bc06bd1500ab108538a4d185400bda8d914efd89db00b903470e99a8cd800bbd2a109c54bc4600b710bc4e66df01300b9b4d73412e873600b3bfe2b6a0dc01e00b749d4aa9585f2b00b1108343c3bb55400b32bfd0dbcf68fa00ab3beaf52465f1e00a961b3070151933009f87a4b241534e3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨301,111423,0xafb5dd60931e1c900afc583cac6265e30000000000000000000abc8296967bac6a00ad0cd3e94d04e690000000000000000000a3df452c8d6340c00a5fe5a04a26714a00b9a5699a2d4b47b00b500d7b2d4c18a300b7d746a8669d10a00b313665b640137000b5c3dbea47d5faa00afd0718391bc02200b3641e8c017536800ad28095685dcc2900af6ba23d72d488800a7752fe75f9140100a5a49093fe6afee009bcacff0693b433⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨318,110160,0xabe61f7976aedbf000000000000000000000000000000000000a918d3a573425ce000000000000000000000000000000000000a177ab6c5aa242900b5b5390d2b8084000b109de854724ade00b3ef605d8daed1500af216a18540f82d00b1e426e45f4768f00abf33d0333d4a1d00af8768f2f301b7000a941af241b7bfe000ab9e15ff4dcb00000a36b249fdb9424800a1e0242426161f90097c6feb1622469b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨354,109551,0xb1d62feb7dcd28200ad1c6ddeadf546800b10bb400d6440af00ab372b99bc2375300af066da64b9f06200a90c6100a8f56ec00aba3d2c1dbcdd4900a549f5f3d883b1e00a7a5432205c1b52009f219049f541bb2009ddd4fd112f1436009387666ac2d7ecd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,110215,0xa50518f9b63d7d900a50e982cb4f381800a514d4eaaef21ef00a1019b8e11addf700a130442194f829e00a14ad9fcdd6abb64e979f2cddc290b76009b02a1c727a7583009b5c44b6f5e9b1100af00e823d89909200a93370d29e09c1600ad21d9a203900a400a74c56f5c0ebf8e00ab16f0b31c447c300a51914c4349c0a900a7ae03a0816bbe600a15bb8bd838b7a900a38990c2bfe000a009b93206e52f80b70099d939c145fe1bf0091046e88da7ca26⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨253,110937,0xa11b1606ecf852700a124bf31e7385a900000000000000000009d27d74c33872a3009d5b9e4656ab44e000000000000000000095407bfc3146a0000974cfe3779347d300ab1452c236c575200a5476eb6bd2826000a93641fe700118500a360b4793552e1800a72b0cee8f3cf9d00a12b7cdd23cec2400a3d858ee3e71351009d7e2f28e0d7668009fe1d298ebff0870097e2e1d8bd78035009723946cb3ad3b5008d39b9576f203e5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨272,110870,0x9d3f6e16e0baa0e000000000000000000000000000000000000997097c83fc90cb00000000000000000000000000000000000091fd2e14a8d1f8600a72b0e23d62836c00a1604fe8dbcc14b00a550b26fa875e20009f7d4706186512100a34769a1ca3ef7e009d47ba4b67cc14b00a1073e8b1fa2baf0099a4d113fb46015009d15abd5271b88f0093dfb536b945fe90093520f758ef245900893b52612674ead⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,110766,0xa34924061070427009d816368283874e00a172d39f7529136009ba15df0774c78b009f683dab413cfe600996562ba2c3af68009d1e071df8baf330095b63dd2cc5f29000991ec8791212e8f008f8ae15155fa572008f483edf494ac420085016932983015e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111336,0x95590f59678193e0095652acd3dc375900956d3f387257fe7009153aafe07626bf00918f705db4aa03c0091b13a8c7f3636500878438a413932f1008b4491c1af649ca008bb68ed0ace3229009f62392dd7284af00999d35a4ff35767009d8b17e9bdfc08f0097b9a5ce2c54dac009b78845eea3f30100957298fe001223000991f88dd2bc3cba0091c676c4a3d7c51009504df8fc40a1b4008bfedac47510f5d00896a0ec945be4c3007b6a9397cebe7d4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,111933,0x91616b4601bcc4900916dd2e30028d1f00000000000000000008d620b57517acb5008da4adc444ad13a0000000000000000000833694a20551ba80087489183381c3e7009b697973640e0dc0095a42d71a9b20e70099914087ca723c30093bf466028e5e8100977de1f8297e8cd0091765c8cf9d03950095281e12b657d38008dd077dc2b9629d009120e74a0c77514008903e9194ecdcdf008117f9aedfd1640007341d5140b94745⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112021,0x8d70a44bfb9ccfb00000000000000000000000000000000000089865527b96e3d40000000000000000000000000000000000007f33972554fc92d00976e67d17616a290091a9bf038d67e40009596924de1c1dfa008fc53b8147c6113009383213b5a99359008d7adce8550708d00912beed3343828c0089c7e6ed1cfa3e0008d2025ca2c6fdb900837e93bd67de5b500773d665a86e7e9a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112458,0x93712ea6976c72b008dac4225c689683009197059b7fbc1dc008bc3f47c547c931008f7d6f7d2c5680c00896fd863ac6f603008d1ac083eff811b00858a5f2984e83650087d52adf9baa7c5007b6579de84c6d220000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114408,0x852105eae00786f00853207d85dbaca900853ba90d9c6299a007f7e243ef9a72bb008102413477e13e600812354a2ae6f85e0071b9b65b8a590bb00770e12ec2634d8c007771b957773e78c008f687f8dd48601900899f1acc939f71f008d83d4f3f57dddd0087a88261b7acb82008b5970728350c7300854238cbbec56080087cc405291b660300813839f33d77bff00830933d0af9d85a0077aca2f01abe0500000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117293,0x7fe60de99b94bcd00810106b1d2d00ee00000000000000000007b1e1ccc46168ff007b984d0c578492f00000000000000000006d4cb769b7917710073167de59891105008b486fb1fa14bbb0085761bdb1ccc8fa00895783805b7b009008372628b6e0d47e008726699fef92b0f00810a4b847d65ab300837a28c8c85dd77007be3813f82e72ee007dd2be2db2083510073b9ff1d73ec79b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119746,0x7b9606b9caf957200000000000000000000000000000000000075fefcdd71760b80000000000000000000000000000000000006957163990aae4e00871a080b1bed16800813e5534d4e7ff300852083d86bb3d28007f337d7acd7be5e0081e1029c96552bd007ba9cb91dc591be007f2d79a2c2fa3fd0077671e3f7cef61800798b0a7f8e9779d006f4cee378b3ff690000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121756,0x81ceebc2b8b525d007d0352ac386b416007fd0d258a4702910079ea58ddaea8043007d791e7b840f7c400774605773f2c36f0079c56f0d13c76350071d1972fd8b58a3007520cd65eb6500800659a270478a3b940000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 454754606241034978142966546252287441791452396096466067057251761

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
