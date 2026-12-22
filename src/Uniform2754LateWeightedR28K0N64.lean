import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,64,28⟩
def factors := Factors.ofNum 4270 5170 4433

private def p28 : Recipe := ⟨0,65537,0xcf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨40,65538,0xd71481848a2972700d7153961562518500d715b222c6a5d0800d7536915b26046900d759268ce76f07800d75c6bd4f69e2a200d72df10cdcbfe7d00d75c3ef1138360900d77560a799251d100d94ff613d69ebac00d545a5b06fbb93e00d9baaa4c82cafbe00d5acadfdf129b2900db21405c705ca1900d7160467e52dfda00db7489637c9374000d75e7f24047186b00dbcbd0200a12d0b00d784c223fc3a20d00dbb8d01159ce4a700d1a17c8f59c418800d7114d5f2dae77800d712053bf9aa1d700d7127dfd6a2ad5900d74f36146228dc900d754f38b97379d700d75838d3a666c0100d7288aaa9b25e7c00d756d88ed1e960900d76ffa45578b1d000d5cee7bfbbfaabb00d54208c2249abcc00d73106bb5c52e2f00d5a7d97c3cce15400d78ea0ead6aefc300d712d04288b302b00d90082f801375b100d75a4c22b43a1ca00d93a8f1fa2b2d9700d77f5bc1baa020c00d9196487097db9800d16bad163c042d4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨63,65538,0xd751625d5c7f42e00d7530d20a5b8b2c0000000000000000000d71ea1affda249600d726643bbdd6ae10000000000000000000d397ee98f39270500d51039a74b68d4600db6050eb36c37a200d742544e321014000db789800fc14cee00d7560175f00dcaa00db81abcfb95a20a00d75430a5e2eac8c00db6cbe9e9a3a68a00d72b5e49a14e93600db155ab4ff95cee00d53f3a08923baf900d70d07b9848d3b400cf5867c963474760000000000000000000d747c886166aa0a00d7496e8b8fbd5820000000000000000000d713d6517d456fe00d71b83517c1dfb40000000000000000000d368255f1b8414a00d3ef0048880e3a600d7eb7c133241aea00d73aae0c125501e00d90713e260147d200d74d66b7fa555a300d90de145265bd1400d74a8ed5d6a59ad00d7ffc9aa15a60ca00d7206fb345d966a00d784a6b9d600eb400d525fe39cca546700d3691930722aa1500cd6327283bdee9b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨48,69944,0xd5c841ca961e220000000000000000000000000000000000000d52dc7f3d153d70000000000000000000000000000000000000d1822cd721e21c500db67b8c4e46e16200d73a177d16674ff00db49be3c619784700d71b7c0bb16f7fd00db196482c769d4700d5cb3eeea1796b500d9ac2de5941c79400d537db8dde7ce5b00d7f40a98993b03500d1f5a3cc89bec6300d392c11248d007b00cb4894476d9d32b000000000000000000000000000000000000d5a9c7e60cea34d000000000000000000000000000000000000d50f93c9031057d000000000000000000000000000000000000d11dc17c7476b6700d7fa8ce9e3be4af00d72b996ba0ae97000d7d1bd2cc649cd000d70c79bcae19ba200d78e8c766b8540000d5acb0bc78474c600d7305cc3197f7e400d519595c9633b4300d56369d33adf12600d18bc733176b0ac00d1102bffc8315e800c96c980050d6b10⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨177,77317,0xd7487905199325400d5666ef64f9423300d711dd39121441900d51ec61cb653a4800d5a253a87a6ba2700d38bc475fd773d700d518ef32becb0b200d1b237c63ebd90900d31667f5060796b00cdc63f6748316bd00cd27321c560ee5d00c57e05aad468854⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨377,82790,0xd123fb35f1dc5ed00d12afbce48bd71e00d12f9521874a9c700cddf0d2d76e120800cf0e39ee24a203d00cf1fb813665f77200c753d6ebe5355f700c9acffc2f6f25d900cb1cceace5d581900d79678083a6837600d34ceabd78bc84000d735154583a904800d1ec917c861eb4400d5a40931cd253d600d132b73c1701b2400d3e249761fd6f5500cf2ad1bf114eab700d1792967670015500cb47d616645c07600c9ebeb9d791179a00c18719e264c1c3100d1220035ae9b27c00d12900ce057c3ad00d12d9a21440965500cddaa61cd825fae00cf0c0665d54471000cf1d848b1701e4600c74704aeab09f1600c9a696a459dca6800cb199a1d974aa6000d5219b4b945ffa600d34af476d6562db00d3ba9b7bb09793600d1e99fb542268a000d32df048ff9b59e00d130bc3bd3c07b200d15d1aaae2908c800cf289e36c1f118b00cf13eebdf91c81000cb44a18715d12be00c7535f74bac902a00c17896b8d7bb5ba⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨434,86534,0xcda5714545f38c000cdaedda6363f69b0000000000000000000cb57ddb2249ce9b00cb7f8c686dd2a110000000000000000000c5225c8a8a4d93300c725164664ef48500d545419e9e637b400d105de50eae866500d3d93c3a28d262500cf720f249904d4600d332d016c8a594e00cdb567353b6719300d1533f84173d45700cb99dacbc834cfb00cf077af94b2d3e400c79cd946d6661e700c71ed5cc688607300bde6db8141e980c0000000000000000000cd9eeffa9fb5f3200cda850a22044abb0000000000000000000cb505ec30d1e74600cb77e04b992baba0000000000000000000c50aa7f8a45dde900c7183f3e605cdbe00d1d0ead0405edb100d10296abbafe18200d153f25c458b31300cf6d2a99f576b5f00cfba54425e9b49f00cdaed23449a0ffd00cdebe89ba2fcbd500cb921203bf8a78100cb80a94e692890a00c78f679000c830600c3979ccae58896a00bd99c62294ff36b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨479,88677,0xcb26725e46280c7000000000000000000000000000000000000c7e8a4b749172b6000000000000000000000000000000000000c1facdb9e92b33a00d1db965f34ce59800cd7b4e283a6cae400d151d1dbf61815800cd0573b3c9a0b8600cfaa6d0a33ed11b00cb2ba368cb1a7fc00cdc914b3e50cddc00c90b504141587d400cb50fa36473295800c3bfa61c61072a400c362b3a6acdd0fa00bb0541833835d85000000000000000000000000000000000000cb1e5813f970cf4000000000000000000000000000000000000c7d5c3e37f421fd000000000000000000000000000000000000c1c0d7a59adbe4b00cf54777d0c8d4fa00cd73427727612f900cde6332ee5c5c5800cbfed1dbef241ad00cd33e94b934fa6e00cb2379ac1465ae400cb4bf7705ae200700c9019ecfe02b85000c7ecfc686946ad600c39f51e9d83e06000bff5ba8b16ee5f300b9a34940097e3fa⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨433,90361,0xcbd7825e97a171d00c9f79ed95afd2b800cb4a277b623330700c9522d9ca1b6b1800c99690b4b38f1cd00c77282b7329d8bf00c7a2f7abe34788e00c52c8676b38774700c51c05b8317a81400bf6add5bd73d94100bd26216cfede64900b567c82be451b6e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92387,0xc39d76abe371b1000c3aa9310797bb9300c3b32f727cf26b700c104143022cb62a00c12e933305678cf00c146c9e958456767eb92961139c196ff00bb59b5059f752ee00bbca08d1a72818c00cb9d4feb9e8f0d800c744109f0abee2900cb175c78cf1eaad00c5a6104bc7c3aef00c9475a50ff427e400c3b90d474bdec7700c737c958d03e16400c1562764597fd6d00c36c78efd33d30800bd0763cd92b1a5e00bb42621f53a453700b30ba744cc1900d00c3a5f1408b25b4500c3b30da5212fbc800c3bbaa0724a66ee00c10baeb7e3edaef00c1362dbac689d9300c14e64711967b3a7eb955c38ec2179d900bb686e18d404b9b00bbd8c1e4dbb7a3a00cdae509d47ece0000c749a83cf5b5d6b00cd22da7ea763e6000c5ad7229c5e8f0900cb54d1c02442b2600c3c187dbf392cac00c9449cd93f8f24200c15dc1ec1aa223100c57b774970e5ccf00bd0ec0572cf96b500bd4fa538ad8d2e000b3213d50f4d0406⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93978,0xbfed70c5d2572c500bffc00e53f65ed90000000000000000000bd46e17f84351b000bd781461bded0190000000000000000000b5f78cc6cf60d4700b7e2b97dc0403e900c7f7c84040dc84500c3883cac61605b200c74f11985198d0f00c1f6a18929b294a00c5837ab779846aa00c10312869108b7f00c373de91ecc862f00bd98db57fb4169b00bfdc9f63e26b54600b951509c696c0fb00b7bfc26be02e27300af59fded0021b6f0000000000000000000c101c67faf6048a00c10927a84bdda2a0000000000000000000bd5bb8bef1e102f00bd8d87af1003fc20000000000000000000b7312aec567089100b90bf77a082c56d00cb0640da92c3cb600c39682d3bf18c4e00c95cda499db422700c304eafb9d5213000c7936b5bd5bc25200c10e4ad57aaf38400c5832ad1dd8e01400bdaeb1ac123b5fa00c1f03ad27653ceb00b96d4e9822b058c00b9d22de3603f0d400afb4cb781c2593a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨708,94398,0xbd2e7ae52974961000000000000000000000000000000000000b9b61cf6679fa22000000000000000000000000000000000000b3b17565700daba00c52c11baca25b5600bfd26252caa44eb00c38e27bcaff438e00bf2a7c5854ede6200c1cd8a1957964b000bd354276efb3cc600bfc030d1a78a3a400b9ea109846ef62b00bd26a33195d655000b572bf6bfa23a5600b516813ffa4f20d00ab813a4903c4cbe000000000000000000000000000000000000bd4535225fafb16000000000000000000000000000000000000b9e3203c0cfe8cd000000000000000000000000000000000000b511addb6109ada00c73869d5814692900bfee494a09718e200c59e88cf2b113cd00bf3da7d422da47800c3e086afb278b1b00bd4c3342ee3afa800c1d2a0d3c776a2100bb0c49a9ec7b52f00bf32c21838084e200b5b0a058840f96800b721f641241332000ad0702876f42ae8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨798,94388,0xc373e0fbc5a34c700bd2e88a18dce7dd00c1ed692ec80844a00bb8614fd63832aa00c11d78a6c2cc8aa00b998b26c432919400bf12347d5107ab800b742f57c88e302d00bb59ab9e425585e00b1cf86fc2d2290d00b340d5a5053558100a91a5ef7d103da0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨474,99412,0xb709290d4dd93a600b7115a49c5d884500b716bbb163d065100b34e6e308d1126600b3800faf7627f1d00b39c571a812c0557eabdd28694e6969b00addf22960564e0500af3a5bfe557fdc700bf58e415a22292d00b9d713ff7b00cec00bdb2733d2cc9a2300b91e4531ea4b4e400bbddb17df5bea3a00b71a661c0c5535300b9b3fee7b78c56d00b3ae48fa8b60cb200b70628aec16db6400af6821eefc5148800af185e327cb5d7500a5a25fc51bdce2d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨318,100259,0xb34f9150ac8407300b358d321ae3a9420000000000000000000afc0484c121f06900affc338c5ca245c0000000000000000000a975835974d776900ab50887eceb544b00bbb43ee7790634e00b725802ee554b2c00bb10f2bb76ce43d00b562ed6d934ef7200b92c2abc158968c00b35f44cb788ca7300b717356349af5ef00b1120576735991600b368c679ec2e84200abd2146469aeb7600ab722aa42fc68f800a305a0a32892a24⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨368,100352,0xafb4df2bf6ad51e000000000000000000000000000000000000ad38eb288e932f1000000000000000000000000000000000000a73e6f14126b4de00b914d23e5033dcb00b3717f5b4500fc800b75aa0e2c259d8900b1bfbb545ddae1100b57ee140679c4ea00afbdd5fe048ff7800b3669ce1e26cb2c00ad59d4ac283d32100afcfd6b2857e30f00a9055078601926000a7cd2c90deaaaf5009f28a01d216d49b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨439,100645,0xb56479747d9a52500afd711139fb127000b3bc9a61346b5b700af1c1012124065800b1e73bfe372327700ad1784068b6229500afbeb897708f52900a99d9446331015500ad108ce5e7440bf00a5086af92cd74a400a50aa3d2c72130e009b309821768ff4f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨295,101845,0xa9401fddafe27a200a94a03f39dee2c600a95082f3fc4f7f400a5841b31ee98e6100a5be96c2186ff3e00a5dfe959c172cd47e9f03205aca70c7100a108fd96fb9447f00a15ad7cf55ca20b00b1cc3271f74c51600ad2b6ed899713f500b11ad0cf067b09300ab6302a1d55273a00af2f07d2a31839600a954eff1df329d900ad0c367ff07004900a5f50e8f04be16600a933f97b42153b800a18ceff78e376da00a142a7131993ad50097cfb32d2187596⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,102778,0xa5924cace86e59b00a59d79c4c200a210000000000000000000a30384ba6f323dd00a32694fbe410e8c00000000000000000009bb3bdc9183948e009d7e6f87fc8cc1100af20d327f7bb46600a973c9508815de500ad606936b03a2ab00a7b61b402f2850a00ab792226237da2a00a5a5416aff48e9200a9543da77487d0500a33de75652b11c600a5a881d671ea4fb009f065ed75feebd3009dbf87b319612340095325ac1c07617e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨333,102856,0xa305179bc9d68df0000000000000000000000000000000000009f6cabf2be0b53c000000000000000000000000000000000000997aa4e22b8f22b00ab6bd07c57be1d500a5d11034238913200a9bc6813f6506e300a512c1e2266ddf700a7de6e00e5e65b200a30a7b2b881001c00a5b4a2c34badba3009f930c4b26ed7d200a314132919076ed009b2eb1daee87729009b1d8bfa610d465009165ca3f634f851⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102974,0xa7d1a09c71f475200a32715bbcc9549f00a71be59ebef77fc00a15bf65a09fb61100a5305900f660f5e009f4f1f003db410300a3119c4075aec81009be7e4a05f47aa6009f4a535ff11286400973db13813fa09b0097501a2da2ab02d008d5f6e3c142ae6c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103606,0x9b74ab2a4d8723e009b800586dbb550d009b8799161c840b20097bccb6fcbd7b640097ff566a25137000099127a51e0f7a2f008f9b7f685b63fd300931dea7985790df0093799f7675f7db200a51e43ffb8fd175009f69574ca17840200a35949923375dee009da45c4808a215e00a16b45ff30276eb009b8c9d860285372009f3bea801cb701100991e4c624aba1a2009b641b5ac8411500093b3c9a26eece3d0091def4db30274f50085a519a3c7c9e75⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104230,0x97aaddce067d94a0097b798b1b156d9600000000000000000009502e0246f8c09700952a82405339a5d00000000000000000008b6c907f1143df5008f2c1826dbd67db00a14838d4ed39868009b9cc5433eeb344009f89b07ec337b910099ddc7d9d37cefc009d9cd3478eb91130097c0545b0dae26c009b6a2e7b30147ee0095447b2df65f6df0097a853f51702164008fca73b382a9155008b250c89673eb95007f1079c9ffe4547⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104514,0x93e9188bec46c77000000000000000000000000000000000000913003da06c4377000000000000000000000000000000000000876f2363bb58cdb009d741c922a3bd100097d36574f8ff19d009bbcbd6ee78bfa300970d6e9e063e3d20099cf80f09d71cd90093f4891503e3eff0097906d893ef68da009159545a5e857870093bbd9a2f406c8c008b5f219ba432cce0081f957aaaef3cd500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105442,0x999e52d44f73b840095033f4af751b440097e8ec4c85cd8fe0093261a08e11e8260095f07c69cc0f2b5009106ab4692e7f5300939437778d67003008d3f58e430182a1008f79094a657bd0d0083aaae749454cf00000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107930,0x8bb97a2d9144983008bd1c43cff90358008bdf84ec96b187f0087474f6ffa9ccab0087b41dc34912ebd0087e9aef8306ea23007b079cdb069e828007f425bd746ac79a007fb94cf02e94d820095b70413c8cbff700911000c04cf76770093f60a94bfa3930008f28c6daa95fdf60091e05b68eed6139008be8e3d91eabdff008f5c333be64424a008905c3280a67f440089ca2ddea5fa43c007fff9e3fd00e2b20000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111269,0x87852b7903a25c1008799e96999571bb000000000000000000083078bdce9b0bfb00836bfbe16ec1a690000000000000000000758d20e89723780007b4c6801b1cc47d0091aa38db70ae14c008d04a5367c17b91008fd703bfb487b46008b11883520abf69008dae969b87351800087a7a8dd4c5d8ae008b2b1ca97c0b1960083a9d33337227560085a884a01d05ec0007d07c846eb6b7930000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113927,0x83548fddd0ebe010000000000000000000000000000000000007df49f9b0e65033000000000000000000000000000000000000719981ad7585aeb008d817fbd2a398e00087d2a8ab3114a57008b9f9bbc23b46700085dcb261f4aa87900897105061537069008363b9899c37a920085f56e6076b7614007f50fcf80895528008178aa2c307e33300778d625283e85d70000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115863,0x894c265970c981c00838f1a0de92bd8300875f928ecf5f19c00818f576b1c6e23f0085305705d928697007f1f5a746e5aea200818e0bf9b6f0a9a0079d91b10ce14628007d1ce9f954aa5a0006de98e413c3e9970000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 22445095343303618737386925534902156363538589472971939850284903579

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
