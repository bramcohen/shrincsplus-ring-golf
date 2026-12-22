import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,36,30⟩
def factors := Factors.ofNum 5217 9570 5878

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d52c8f91c6088d600d52c8f91c6088d60000000000000000000d72c8f91c6088d600d72c8f91c6088d60000000000000000000d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨474,65538,0xd5c31b102c644fe000000000000000000000000000000000000d72534b51790012000000000000000000000000000000000000d75280dfc8f276e00d90676afb50688700d3fe3afc7f13f3f00d95e5189449b54b00d554a473acfc65000d9d2e5f738dfa6d00d5c39cc6099a73000db35f69eafce39000d726d78cad2dd5300db9256f5ad3a5e400d75ea0e0f50c07100dba121a26ac3da900d102d90dce2e12d000000000000000000000000000000000000d9053042b893245000000000000000000000000000000000000d9535c2ff5f50ba000000000000000000000000000000000000d98718f4314ce6300d74e841ca73755000d72797b85c2451800d7be737b95713ad00d78a96fa5f92f1c00d929611787acb3600d9057c067af12b900d98a4c941f4ccab00d955457bef2dbc300d9fc47ff7e354f700d99543178fe183200d9ea9cb450f52e700d1fd670bbf46ba8⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨718,65538,0xd96a2e8983f9a8b00d92b86f2fc649c900d9889b4fa1f807700d941e356d73123a00d997bdc51c6098e00d9441fc415d44ea00d985cd84ade7c7700d91eae82f8b7ebe00d922fdcd6e9f42600d71a4c1ae6b4f2f00d349830423e122f00cf0cc3803f8f5f2⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨451,69668,0xd789a18ff4f666100d78f5da7ab818e200d79321db307c98700d5be4a4a837d7fc00d5e6d42a5dbcdca00d5fded5635ae6fe00cf4e393c55677e700d1e920927d82c7f00d34bf363c8c86a300dd45a0f7f252e4600d91c29e44a52bf200dd29496e6c4bcbb00d7fe1695b86ebb000dbf4e516a732a8500d795b2c2935cd6700db70a26c35700c900d7064acfc5244de00d98945954bab1c300d3816eb10077f2500d3141aab0815c6800c9384cb1058ecea00d78a6be58110e2100d79027fd379c0a400d793ec30bc9714900d5bf7437b5c7d1600d5e7fe1790072e300d5ff174367f8c1800cf533036378223700d1eb9c0f6e901a600d34d3122414f13600dba866ceccf2b6c00d91caa424da8dc000db84be576bfa0ea00d7ff04089bcc29a00db488f5d00d7ee000d7967d181f7752a00d9e5f13420f501900d706dfc65e4976b00d90437c90b6493200d382ac6f78fe9b900d1547e8001968f300c93f7c9064f27fd⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨565,77419,0xd5640105d79fea100d569a632967e0840000000000000000000d35bf1c80ceff3b00d37b5af15d794dd0000000000000000000cbdc8764e4be91200cf282dc033a721f00db8cc8dd4661a9600d74d7091d24174500db43fe6571a2c5c00d70a187a8a9c67d00d9dfe433eb0017d00d56d8b142fc4c3200d93208d52d2d03700d39007be20923e900d71299acf75d1eb00cfb8e0c4aa09c1e00cdad61f8a75e2c300c5644c8baeb9f5a0000000000000000000d565811ba36d2d700d56b289f4a8b3df0000000000000000000d35db21caf458cc00d37d273744ad8f00000000000000000000cbe463931a9993500cf2a86aa9e2d57300db047142c83bb0c00d74eb07475d3dbd00d9ab218dc21e74100d70b20e2306ec5900d93d636cb65cc5200d56f0f18ebe128e00d796e3fb2659f7000d391db98104c62000d56ecd18ab9e23200cfbb7594dd8556000cd1fef7afe1909c00c547237957401cb⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨579,82856,0xd3102963be6635d000000000000000000000000000000000000cfe698adfc1cb04000000000000000000000000000000000000c980d8f6f3f502900d96ef0219a08df300d52c8d7fcf8167f00d916defe641b07400d3bc8a74486c58100d77ae36a4d3327600d314165bb7f459d00d5b2f72b3a9de3600d1076ca60e7a73c00d34df66fae33ff900cb9ea3805caa9c600c9eb4d19123e0cd00c13d0d391816617000000000000000000000000000000000000d311de9a7b459ec000000000000000000000000000000000000cfe9d0b9ed35625000000000000000000000000000000000000c9823f8aa7567e800d7e3fb88d4f62ac00d52e4f19bdfdd9000d7719ed281a4ff800d3bf348728a2ca600d5f80b9a113543400d315cf0ff78331900d5231ac0db21c8100d109185cf0b2c3000d1c2307bdf390c800cba0240b215dc3900c94cf5c8000badd00c12cba09896bceb⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨651,87086,0xd578533d3cabc9200d1cc5018d3fd53400d51052158df8aff00d140b6e55eec22e00d359ec191aa7dbd00cf6cd3bcfecbe5a00d16a72ad789945c00cd2d22c72027d4900cdd8ab021576c5500c72b319d5d1d8d800c53dd8cc3a4576800bbc1eaa7850cdaf⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨538,90998,0xcb8aa9cd0a22d8800cb9792b53b63df500cba00d46bd6c77100c7d0f07f8d6af3400c9130d5d3b83ec100c92b50abbb979b346bf8a6d1991ca7ce00c3060addcc4f1b400c362a8f652b5c6100d38400c0d33d22e00cf323634fd58ebd00d30997a930dc14300cd936f182f6335800d13935bb513872f00cba5d411edcfbb900cf26475d6e21eb100c93ab624af3757d00cb3a1deabd4fa2500c39b57bcf801b8400c18b6f09ca1b03e00b91cd711919977500cb8e0e4a8a79b2300cb9af732bbbab9000cba371c43dc350d00c7d6f947c52a80400c91611c15763b2b00c92e550fd77761b46bfa8dd387d1ee7e00c30b172f22fd34600c367b547a963df200d36fd1d2bd1fcb900cf3459c8e98d39900d1fad7fabe7631600cd9655b243565df00d12c8eabf6000f100cba9388f6e2695600cf1db392dcb98b600c93dba88cb171e600cb3a6a941a1c59000c3a0640e4eafd1700c18601e9f61efb800b9261e025044089⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨591,94097,0xc7b7d9e1db3719300c7c5e71101e81540000000000000000000c508534a87a92b900c5375e4798375590000000000000000000bd296d70c3d47a600bf4cad931323dd000cfd3089731610ef00cb6b8a3428857f500cf34fc78244031000c9ce0ec8fd0a3dd00cd5f7cf673b7b5900c7cfb127046a6b300cb4492b5ff424a700c556c7d6b74a4db00c77a968913a274500bfe692d8117820700bddf695cc84fd4700b5531d42dcda70a0000000000000000000c7bfb2e03eb688900c7cdd424d7863da0000000000000000000c50edeea193ba5900c53e27d370f2ba90000000000000000000bd44be4765e645f00bf597d86d535e9200cfbbca8e65ae88000cb70e8a7867ad1900cf2796919c9064b00c9d5321965ed5af00cd51f3a1e32057500c7d7abe9af2c49b00cb3afa1f0e895ba00c55db8add9891a700c775de2aee11f5f00bff45668e06a50a00bdd8e0f4fd1ab0700b56176141a06ce8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨642,95616,0xc3f0d601b4ae245000000000000000000000000000000000000c145b778e49f1a3000000000000000000000000000000000000b9dc8ad967ebcde00cd088dd3ff4668f00c7991bcdd97f38100cb5905ef4fc362f00c700646cf3cc17900c98414df8e864da00c3fd58fde9a64db00c766624e469f88300c174f02d31235ff00c3acbca8543c57c00bbd9de1f2a2e53700bb0d89536032ba800b14ddbb106f8502000000000000000000000000000000000000c50491c215d303c000000000000000000000000000000000000c15aedf2020e449000000000000000000000000000000000000bb19e7e701625a300cfb95519780a65600c7a9e55e1895cea00cf1fc93b447ff1400c70b5e87eabafee00cd43b389185976000c50ae710c5bdf3a00cb2aee2f5a5841100c18aa85a04ef3c400c7659cbc4782f5200bd038fbc4ec9aba00bdc1a4e6a6aaa0700b18e04b0a40d800⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1495,96270,0xcbe826fe3bca0d800c3e37d5798f695c00cb3c14b42a06e0600c32e19ce7853bcc00c9601ceec006cd600c12b5545a5e98ab00c73ee1d5f6a461b00bdaab1c9b6955ec00c368730fb9b033200b7d5a506c73cf2e00b9b6d7909c8926c00ad8e14a01303b2a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨872,115138,0xbf153bfa0658ecc00bf202d67bd814bc00bf275d4dab659d800bb0921be6e7f56100bb3a12c4cdc08e000bb55f5a2df1a45346b1c85b739d490c200b509f44cac39d9500b5668a1468531cf00c9280e5d83c3cd000c3683225157cb7100c740633bff1add400c174f9ccb19058700c526ca0cce22c4e00bf2c42d04e0ff2b00c1b5b4f4965cc3200bb67a7b49c8af1100bd89c3a5624f1ef00b59f33c43742be400b3dc927cfe47c6d00a9ef72aeed7bca5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨299,112701,0xbb21a36aa477f0f00bb2c395a16e3e2b0000000000000000000b729d03d0f60d6a00b75fb782a23fb770000000000000000000af31a79559b1ea100b1480d38259d4a000c5223601b4e41e500bf5d154c5f4472300c340c8019372b8900bd71d02728fb04d00c12fb303451860c00bb339e877d467f500bdd926d45390ce100b783b7344d57a3400b9de46c214f88ce00b1e2a5e2baf499300affec732c7ebe3500a70bab7786afacb⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨329,111159,0xb73e5805b27bd5b000000000000000000000000000000000000b36a7f12d621bec000000000000000000000000000000000000abcc41754bb1fe400c12808ab50e674f00bb63a73988a887200bf4c5033f0539fc00b97f7c3d61754c100bd418719aa8d3ac00b7471cb576d2be700bb013ef7c5cf66000b3a058d53c0c4ee00b70c73b95befdc600adc8a380dbb726400ad1558e0f43787800a1f778cb9b7a95e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨360,110446,0xbd3a286a45c7a8500b7777fd872c516c00bb62a823c841f9600b5971ccd65c0b8a00b9582aaab9935e600b35afe4225d68fb00b70fd81e7b81ebb00afa2cc7f16006ca00b30ad86ea2d10dc00a959705b57ed1b700a909d824bf12392009d915e8e4e8ed8a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,111173,0xaf4a69fd4f1dfe800af56b157977707300af5ec1ce684a9a600ab3baa2af2b4d5700ab76e2ae57eccd700ab98a0ef458e51246a1b9bdbff2c028000a528cc7d6bd811000a593bb5a2866e2000b95246628fb6c8900b38fc014dcdbe9300b779fd9c3e50cd400b1aba8b0452339b00b56745e36222eeb00af64404fd60bd1e00b310122e6e6ee4900abae0a75ed4de0900addfdb5400ea80700a5d52cfee6acfd500a3e8958edf976d3009b013983fe63994⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨281,112088,0xab5d8212229a21d00ab69d544f974af80000000000000000000a75eaae27438b0200a79f7aad197aca900000000000000000009f4a50dc247cf1800a1714b0bb18a96b00b565d1d4b172fac00afa215c809e34aa00b38d1c221e0329e00adbca8fe71e544900b178ea8586a6bf200ab726f87294251100af234b00ee8e5cf00a7cac6d7eb6edb500ab1dcc982b0c2d700a310f23bd572d8700a123fb1f626899700972cc12369d9096⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨299,112241,0xa77fe027b552ac0000000000000000000000000000000000000a3a8bb48f2269cd0000000000000000000000000000000000009d0128bb4ec420400b17b53c54bd64f300abb7fe975b7de6700afa53a11474a2d900a9d50b95e32486c00ad924529a27430300a78a47305f35e6000ab3b985b2da03a000a3e91a4744c031200a73fd9978310cf5009f034e92fcf694e009d4995819d53b45009320ac2a6d3c767⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨322,112329,0xad978bb9fc30f5600a7d537da05fd35e00abc40f62ef670fa00a5f3938049cacbe00a9ae51fffa9e5f700a3a12fd9c78c49f00a74c5b0a487bfd6009feab828f85248900a33e1f30ec25d8a009988d76a5aa06fe0099410798b59c48a008dd25deb4fc3ea5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨276,113345,0x9f8ce3577358da4009f9ba6913ad88fe009fa558a79718bee009b7360aad7d5e93009bb8c4b44b2d6a3009be04e69000076d46930946819dac075009558c394e5841860095d25eefecfa5d000a9b78c4522ee93b00a3f44fe7bd075a300a7e1a317695dc0300a3065834a183e1400a5c0828c418052f009fabf3af236594f00a34c605ec174339009bf9654821922df009f1ed30d1aaea4100970e65caff6e33400952dcb3e2f69a59008b38cb30895765c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨230,114268,0x9ba46cc99c79b32009bb33c16ef0db530000000000000000000979f18fc660c82a0097eb28f47339b0000000000000000000008f950a76e8c5dbc0091b4bbef56f5f3300a5cfdebe5e89e7d00a1055b267fe6b6c00a3f9064488a9a87009f10a75be9eb6ab00a1d6272bb843bbf009bbd925ecef1a15009f647cb7aa4059b00990efc18f194f81009b5804db52ee62b00933f77383bcdc0f009170731e44243d10087740d8f3ec7ba0⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨252,114292,0x97cf6c2099f4c4a00000000000000000000000000000000000093fab821bd9d9680000000000000000000000000000000000008d3e2d3e9d9f30500a1eaa96973ad428009d12e7bbe3a14f700a10b9d83b7e2e20009b1fe63b20fc2a6009df6563a5259c330097dbeddfcd1021e009b83d7e71f4e68d0095233906e03aea1009784b71dd1f5c80008f364e4534d5226008da3aa83086587e00836b44959e4bced⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114201,0x9f076a4cc70143e0099257e2b6114b27009d1f86ee949248500973395b43a4363d009b0da17191d5c2b0093faa54b457a8ae00979b5c870dd82d7009127ac23b407ceb0093881fd299108700089e81944fdcd4b700898d9b8f6387490007f1c4cc851190d9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114785,0x8fdda73fb7cf57e008feed12b6986ec8008ffa45738b51596008bbe4edd4365377008d077af35c85fdd008d1e470c88b962f0081cb6615d63781000858c1290f5722ce00870c7c2b560d500009b153a0ceff10f7009533b9bd7cd4fcd00992b975f26bfe6900933e48fe0d68e9800971395b1a6c1089009100eda66bf79f6009394076784bdaa7008d2c9ac0c58a16b008f5a3c5770d15aa0087392ab68340ed00083a0a7764d14f7b00756b8d30a9fa59d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115385,0x8be00e077a6176c008bf161fa10beb7d000000000000000000087c827f08a4e211008910938ab0a859b00000000000000000007d6a549fe6432a400818f479ceb0cdd90097155a6ebce9e26009132c88ad712ce900952a589a7201351008f3c1884bb98b9f00931230f2d51e731008bfd50cd3e0da86008f989e154f5756f00892dd4fb98eda4b008b7a9a3222e0f7c00833d608e67e5baa007b288035e882ebd006d2bfe75f06a14f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115441,0x87ec9c535f9ce3f00000000000000000000000000000000000083f1275b6ae263900000000000000000000000000000000000079663abdb241fd9009313d0e65dc51bd008d31016f2631b41009128b77104a4a7c008b3a78003be6457008f11152ef4e31a90087faafbf27f861a008b9783c4eee367e008523f6b2bd667df0087767524a7594e7007dd0b935c4085d9007135fa92636eb0c00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115809,0x8f1118a92a1cf1c00892d95ee84920de008d242cd8de6aacb008734979635b14af008b0911f1c3c856e0083e517aff41046200877b723d8be50d3007ff2f96493ed27200832ec5c3c7b3d7b0075a053ed35242930000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117699,0x7f78936ec04e057007f8f01225f4b4e3007f9bb41ab793c9d0079dfbda60f8181a007b44dfc2b3ca1e3007b6eb913d48830e006d01374db55bab300713a895c5cbbd100071ae9798a6bc93f008b06c8edb1323460085202db8b3f442d008912a91f07a429e00831e1d087325b820085da68dd263a869007fa45b3fdb1ca7c008331c7daffdc0ba007b89293c26c9b4c007d52d31a74eb8690071f33418d52f6fd0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120537,0x7b3a37d15361582007b4c8f4cb5a4655000000000000000000075634bca560b24c0075fd944902ec114000000000000000000067837df61a77b1d006d44571c96312980085d95ebbea73da2008100df3a8bea67a0083e1975609ae0d5007dee791c4a11434008190db41fc3b66d007b58b3a0f203287007df309472be676b00772e440855c1117007927c9c3b2be52e006f0161abdea7e7a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122970,0x77049ef3eadc40f000000000000000000000000000000000000713a1fc056ce816000000000000000000000000000000000000638f91d6b386623008192dc1be332e1c007bb160b701ffd96007f9127e4dc850a0007997408af4fbf4c007d44f68785aabdf0077117f3c090b36d00798ad007384cfc30071bca6cc161aa6b0073f0d74f5002fe8006983bdc9ae32a560000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125007,0x7d4804c5169915f00775e4a1bc3ea837007b40a5476c7fa2e0075423491cf46c660077f98c777f55d6800719f59c250ad3e30075266581e611816006d1c6eb649c1c0f006f691ae01a95dc1005fddad2760f8e0b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 56533945680624851536774535958803196501103570363337631994973242

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
