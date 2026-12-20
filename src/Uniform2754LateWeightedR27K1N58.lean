import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,58,27⟩
def factors := Factors.ofNum 4285 5267 4462

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34ad634f999b4700d34ad634f999b4700d34ad634f999b4700d54ad634f999b4700d54ad634f999b4700d54ad634f999b4700d74ad634f999b4700d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨58,65538,0xd5cea959204f5fd00d5cf67bc94bb7970000000000000000000d72b2cd0f31b08200d72dc0dcf811c140000000000000000000d74b91195f7684c00d75f60eedc3cc7c00d90d897d38458d400d505ef68ca7a37200d967c2d4c070de100d55dc14cdf239fb00d9dfa225c0f377600d5cfe97271f19c900db3ecb9f2ac9f1400d72f63b48daf95500db9f92dfd4f968000d76b80f0085657e00dbb8d160f70407600d1bd1ef2f6300760000000000000000000d7253c8cad6ed9000d725b6f56f113990000000000000000000d77af6eb5a693a600d77e47aa8f0b3c90000000000000000000d7a290f4183f83c00d7bc0ac46da1b5200d57a22f38262b2a00d54c3c1b360250100d5f8ab36f53409500d5bb848f68796bb00d750445b75783ac00d7260a5af4c340400d7be682cd91fbf200d780624026bf1fc00d92105d980cfb4600d7cba22bef86d4300d91ea131b7cabdc00d1e7ce433540bfe⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨75,65538,0xd72e45d5395e88f000000000000000000000000000000000000d70d8b992060e7e000000000000000000000000000000000000d5020aa3557076900db2ceecb0a3713700d71498f42843f1e00db46e746fb5619600d72a80bdb20d19400db55329b085e40100d72f388a40c8f7200db49ec0a27c210400d711d02655f768800db018f0a732ede000d52c78472d4a23300d70547e6e8f8f4c00cf26d2253a7a0fb000000000000000000000000000000000000d77f1de5341851b000000000000000000000000000000000000d755383d457c4fd000000000000000000000000000000000000d54359a9c64b6ba00d7ab45a8133688900d75ed81e3e41f9b00d7d0c7a46993e9300d77a8adb701e50900d7e5de10dbcce0a00d78055fd5c917d200d7d6f56e6add96300d75ab52399d4c7600d76f0b8aa2fc80c00d579e885e56aa3500d36207c4177df5100cf68d14f6fc0aa1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨191,69073,0xd7bf5596fca06d300d75c8ed21e844a300d79edf571194d4500d73d688ee6b3b0300d7662807eed88e800d703480851cfeed00d713834b1dd364d00d5619500088999a00d5411d63c8c949f00d313af4fcb1096a00cfb0766afce33be00cb1c3b608a6260c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨332,76309,0xd3e5d4864b3c77100d3ef014f8afc76700d3f507ed1f9505500d1e4bcb04f5a11e00d30b5e2d721323900d3199cb713fc15300cb86a90828a3c1f00cdfdcd81de62d1600cf543dd754c951f00db041dbe969c2c600d5b7567d510588700d9afeca68ea5f1300d5651d5fc4b634800d94749e908c25ae00d3f922e66029e4200d7af295ecadf67f00d322a6ad5adc66000d59bd3a68284f2500cf887870c4e783d00cf3d049eee731f800c5ac0d184ec624800d3e2fc44291950900d3ec290d68d94ff00d3f22faafd71ded00d1e10b2073e234b00d3098565845735000d317c3ef264026900cb78d46cbec7d6400cdf6e3342974db800cf50c8b07a5256f00d7777d5591e63a600d5b5100b64e60fa00d738faf3ecfbe5600d5633bf8e4a6a4100d5dbd09e2ddab7400d3f64aa43e06bd800d53af5da62055d400d320cde56d2077700d32e376e4beaae400cf850349ea7088d00cbb3a56109bd2c900c597a3a684459e6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨469,81454,0xd194af3d1476f1900d19c0d4f22048470000000000000000000cf769c523c88e2700cf9ab7c6ae0c1b10000000000000000000c9375024f07e9ed00cb4d8130115278a00d901c3891738e0800d3a8e91f7f65b0200d7901ff9bcb5e1000d341db51f00187200d718ca062abdbe700d1a125f1be9d2f100d554707b3bce56300cfb28be2c98305900d32627ff1289d8900cbddd7da52ac20600cb2f68300e530a100c304ca1ce5e23680000000000000000000d18f4a15f83762300d1969fbc627fb530000000000000000000cf6fc0ef3f4173500cf93b67c80b48880000000000000000000c91efa38f430ff900cb404595c6d820a00d575c64f0f39b3800d3a43a633927f7e00d523614b45505b200d33e1f39e31bb0b00d39a36fd820ccc200d19bb2a25ff891100d1f3d157ed379ca00cfab728b50a621000cfb1e7af657cf4400cbcff5641ddd20b00c7b0de6b35e71cc00c1b6fbbc0b887f4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨474,85027,0xcf30c0d567eaf85000000000000000000000000000000000000cd0dea6b2127196000000000000000000000000000000000000c709dae340b205800d5b37c5a13f611400d16120dce1e7d0f00d5432055f63af1d00cffddc908f02f8500d3ad0522187376a00cf35678b439c2ba00d1e4aea5c10b4f100cd2467f6cb1ee3200cf768158be7407800c7efdc0b92ec9a600c7704e99dbee20e00bf06ed2f9aca971000000000000000000000000000000000000cf29683fb282718000000000000000000000000000000000000cd04dac175f5729000000000000000000000000000000000000c5d99469dd37fc800d33cace8178813a00d15a84618ad34e600d1d8383e936e38500cff37a0ce6f206a00d13a8e6db369c4700cf2e026822d4fd600cf6569d47f7c81600cd1b1e0b3b50c2100cd15f90d129e06800c7cf4c8d0422b7500c5095525f0a300d00bdacfed88b4403b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨454,88070,0xcfdeded1bace25900cdfe1617079f9f600cf57ebb71dbed8f00cd5fe11a6867cee00cdb35b433217ddc00cb8d9df25e5a20600cbcbaa4ac22f01d00c94ad6d43be5ab700c939d26cbd84a1b00c37963087b9599c00c12749879f3fe4f00b955808f1d50538⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨311,91172,0xc7bdacb216a008400c7cbbea3fed042700c7d4fc4b86c71b600c514a48ffcab65000c5436cf00716dda00c55e14e9ac226f172bd2255792dae61e00bf5ec1221fc86a600bfd393c341a5ec500cfb0dc370dd1c7d00cb553a5f5f19b3100cf2841ed20a54aa00c9c20adffb9d6e700cd5f27a7ba49a0d00c7db47ffe1a2b8000cb4fe80d1f2136000c56eff29a8cb71800c77f97969e0b02d00c10d896f35c389600bf342c8c5138db500b5ec2f60d800dba00c7bec5f45efa7a600c7ccd7e6472ab4900c7d6158dcf218d800c515a1a169e23f000c5446a01744db7900c55f11fb195949072bd27f0f1c8944d500bf6095da270c72600bfd5687b48e9f4600cf192bb6b83b77900cb55eee89bdbb9200cd834fd420d16e500c9c2fcbb0a8c8a700cbcd876c1bc864300c7dc614229fd2a200c9be3bbc56b5dcf00c56ffc3b16024b700c705565d6b09cae00c10e73cb39658d600bd9eeb77680c2e100b5f12ee395e5191⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨376,93589,0xc505b14669ac9cb00c50d8784b971c840000000000000000000c151da838800a5200c1873d5fe08f7e40000000000000000000b9f650aba11ad1c00bbdd32b6b78c87000cd0b492279c6bc600c7a0e9734ba282b00cb6488e245c861100c70ba8cfe2dd65300c99c1bfef5409c100c512fc852b56a0300c788543d2856f6000c1aad4ca99afc5700c3e9fb304e6301300bd51903cfbda2a300bbb6c04bfb312a700b34f61376c2abeb0000000000000000000c50bf050d3df61400c513c9cfa9b7cf80000000000000000000c15cb3d6ad1250b00c1922afce6947110000000000000000000bb0ba1e5b439c6e00bbf39d1d619cfe700cf317e1ebf5efcd00c7a989f7f00acf800cd977fd35df1fdd00c71143c025a90f100cbd7049f6f1f50800c51941074cfac5f00c9c06907c65324300c1b5cf47791902d00c71802b81f0bbc100bd5cf19e1a3d9ee00bdf577d8d7a139a00b34e4762a45d337⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94561,0xc139bae01763c99000000000000000000000000000000000000bdba60e75698ab5000000000000000000000000000000000000b7a2a351dd4b3ae00c93c41293b50ecb00c3eb2c02cb0d5c500c7a24c95d1e281100c33902ead35a6ec00c5e187c49c2f37200c140f74ff38e55500c3cd7d15830a1d500bdf1e5106d9b40100c127d0d7420b8ec00b96882851b0fd8e00b904b24332cc66100af563350757517f000000000000000000000000000000000000c1493d5e41f0242000000000000000000000000000000000000bdd7e6241f34129000000000000000000000000000000000000b7e3a105ef271fc00cb697619b82385f00c3ff6a4eef6005b00c9de17b85c5af9800c3468444a9ef91000c9132e626f714b800c150944a2719e3200c707ba57671eabc00bf08031469c986f00c35219d9872465a00b98de8dbfd094dd00bb29f61e7dd74dc00afbccf6dfda46df⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨918,94846,0xc7a6a78f9c32b2200c131e6ba3dec98200c716a880fb116a400bf86711489a2c7e00c53f3ec242d4b6900bd91b204492dcba00c32de621b8a0adf00bb330bb9132ed7d00bf726a82bb21f0900b5999bfb5b3bda600b73756d1f100bd100abc9d156cb2fc71⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨523,100451,0xb9f9db9a1f1c8f900bb0510e881e74d500bb0a6908915f49600b7326bb4e041c8d00b761f02e777e44400b77d035558ec61c72af984e46ed73aaa00b19f6cf3031e59e00b31209727491bdc00c357682ded506a100bdd311d4c4fb2ab00c1ab58c2ba2dfe300bd17edc556ed44a00bfcdb227ad5160100bb0e0d20c67aa3800bd9aed1d7e3dfb600b78e3198053547300b9d90b3000128c900b33aa0b834152cf00b1d2b203a08e1f400a94bb08c16fb54b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨310,101347,0xb735104b44fb57b00b73e044f79f3da30000000000000000000b38d229983a0d6900b3c56616953320b0000000000000000000ad362e8f106d6af00af1bf3df120e21100bfa3929b9fc892a00bb18b5c07ac2b5600bf03477df79384000b94ec5214a44db900bd1843432b67d6700b74440bb824154f00b9fd6977261ce0b00b3ead7d6176364b00b73d71982df46d400af8df0b706ee9b100af29465d596b6fe00a58fc74f67fb34c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,101403,0xb38588e352de5e1000000000000000000000000000000000000b10dc52652b5aab000000000000000000000000000000000000a9ffb9a793b360f00bd00c461166cb8a00b754efe14075d2400bb3dbb98c4b740900b597b9aa750647b00b9595ed5eb1aaa500b38df5e7e9decbc00b73cc1dbe3f9e3600b12c11b0717e6ce00b38ce3924c2114000abae7d8286f2cbb00ab6020d72bf57bc00a1b3833beb165ae⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨441,101626,0xb93f2fe1811081200b3a3c3d10b3014400b789b8976ea7d9100b1f4135b57a3f8500b5a900301e3ca6400afe2c353a74469400b37dbea6a10006c00ad5a7671203a03a00afc24d01dcee01700a79e0aaabd88ebc00a785fec009791f9009da56344a69e72b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,102808,0xad0a2bc717bb2e500ad12b6696f671e400ad185287d6e9caf00a936ae5614cc1a800a967ac4812307cd00a9839682c63752e72a175eae9228e94b00a38e85dc1e6c54500a50758a1392f13100b58df582049013100b101b1fba44357e00b3e3cb591e3203900af2dc72a58b1d1800b1fe5b8c97447cd00ad1c24f2df5b0f800afb9ba9289c084f00a9954d406fb560300abe69524c6496ab00a52e910dfc4738200a3c48c1d4b96b9b009b320de7858bcd0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨267,103774,0xa9429a289debd7400a94c040ffac391a0000000000000000000a58f9a0c3f8586f00a5c930c6156340400000000000000000009f3451c8edb613200a114c5600499d8400b1e2608ee2fd6fe00ad34ec30640cdbd00b122fa3149f1c6400ab676b54f1621d300af326968f8f74c400a9529288b8eab3e00ad0e3b34b24fe3000a5ef879f9b6fd9b00a944680d0a873b500a182a38f9c68ceb00a13045207163c8b0097891d6ac097eea⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨333,103889,0xa593d488919be30000000000000000000000000000000000000a30f63ad2ab5f4e0000000000000000000000000000000000009d018a0c00b324200af24e6bebd3502900a974934288615ab00ad61a1fe7ea8f7c00a7b27e5e56d075700ab767b5481f2f0000a59ca6fc500e66f00a94e109cb354f8100a32e3a0e2cb265800a596ecbf2b996e2009da8f06ce565bfb009d6e50e1b85b30d0093b5f30f5f1ba70⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104038,0xab691a3b56bd61e00a5c76354ca163d800a9b314a3e0578a200a508e585125b56800a7ca8b17b71a3d800a1f330feb42b9b200a592596f720a6bd009f5e426b377b02000a1d1bd0d369907c0099a39c101bf1b8a00999a6175f16e571008f910207878ebed⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104733,0x9f1672443a35cb4009f1ee6e7250b9db009f248b78f046b9e009b47de67cd08b9b009b77a3d9f9493be009b92a568f5b91a8009382d0af40a12090095b32b7590a88ea00971625fea109c8900a7b90183e62f4bc00a315545352c80c500a7073a9feebf4bf00a13eea0f3b93e4600a5112f8ad495be7009f28481c911096a00a1d299f3a66fa83009ba39e3ed30fb22009f01055e0d60c4800973c8f80e40e07e0095b65db42fbc5c9008d26fe65ed61b3d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105000,0x9b469f172972e1d009b501f5b3dc9e0d00000000000000000009790a227ea9ca7c0097ca30e7488ce0500000000000000000008fd495496dd7d570093075a2dfab86a700a3fe675bc3a8c47009f401d08c6f520800a32fe303757684a009d6fa4bded5cf4600a13c3c29b419df1009b56a3d150710f8009f13c14719d4e9b0097efe45d5fba8c6009b4673530fe6d72009375242866976310091817884570e5ed008505d8a74618387⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104802,0x9779b2993c4611a00000000000000000000000000000000000093e4b29f27fce190000000000000000000000000000000000008d003569848446200a11ea5c62059674009b676b4abd9ee1c009f561cdb46b978500999e139aa6a6933009d652a6490e3b080097825abfe512eb2009b37d561fcf8bbe009510f09c74aa9a3009767777afb88e08008f3f3cb647bf1dc008978eb534208394007d515726cd822d2⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105119,0x9d40d82cd7ac5d8009791c2fff055c86009b7c8140c0515fd0095cacfe686cceaa009986a7b6a2a56950093a0a335f09c6c1009745f9680deb96e009109a4b17914e760093468fa8fcdedba00892cb15d1e88ea800813915a6a26921d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107001,0x8f703b3b1839a3f008f837eadb8069d8008f8e66e15b8d302008b32a9571dc76f0008b8d2b77910fb92008bb9ba8e0d1c970007f738c71cbb338b0083c6591f99bdcfd008536fec857fd9a900995b2f73d7587ee0093af829aa72f258009791a32233534600091dd9bf8227fa31009588a33e5674382008f95d56e0e65ed9009329bf8295fb52d008bd5e100e175d0f008dcd9a51f6a6d380085688cbec35e3530000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109643,0x8b5b14e8bb1d2a4008b6c0118b5a7e590000000000000000000871890ac5f55ab200876efd049219bd600000000000000000007b17ddbd104b368007fd4827589e346700955db2f68d731cf008fae235fb3e4806009389c7a5b15f3d1008dcde9045b010e70091741c701767de5008b773abc916ed35008f13669aab27c630087a43f2725b67460089d1088c0c7dd80008173c9a513fff370000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111527,0x87489cd0c8c39470000000000000000000000000000000000008323ceea4570dae000000000000000000000000000000000000772096d8e72105400914dac13f4288b2008b976bb382532e4008f7159e20d471830089adb05aaa25a03008d56ca1a8a6beeb008755825d9e56edd0089f6b82edbdd0ea0083713b6ca1386640085b97aa7767050c007d180bd65332a170000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112794,0x8d33f2a77c7d6e70087762af2f1526ad008b50a136b5257fb00858511707ce76fb008932b0b27db45ed00832cd80d913ccd70085b26c572131bbf007f214290dffb30a00815d147d2bf951a007359007741dda680000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 9996328086016999251158194200533216383503815986007428603010031436

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
