import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,54,30⟩
def factors := Factors.ofNum 4297 5341 4484

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34f7c238a8bdf900d34f7c238a8bdf90000000000000000000d54f7c238a8bdf900d54f7c238a8bdf90000000000000000000d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨65,65538,0xd5ccfe6d9c416db000000000000000000000000000000000000d72c10da1ae9f4f000000000000000000000000000000000000d75ccd573a9f04800d90c2a9a780262f00d5049b8357586ed00d965ed0fc55e52700d55bf9cdc20c19100d9dd25ebc942a1f00d5cd8023797790d00db3d0f22dae1b6900d72db3b1b087c9100db9cef25a05af9c00d768ed5866b894a00dbb3f99f2e9bec100d196fea61e6f542000000000000000000000000000000000000d72894bec43aae5000000000000000000000000000000000000d781ddc2dd104a8000000000000000000000000000000000000d7bf79bc1d94ea700d57d7fc8a4e1b7700d54f85ae7e9746400d5fd261ed65999a00d5bfe5984f9c3c800d753394e34d18f300d728e9503e7c42200d7c23580d04ea6900d783ffe999d827900d92334c73533b4200d7cf4937a4e5ffc00d91f36599c5f6bc00d1c2dbdb3a42339⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨176,65538,0xd7a306d6f49b8b500d75a175a8aa195a00d7c750a43474e1300d775014cd736fc900d7db1a5a2f57a2900d779dbfe4d0242900d7caeb8c72de62900d7531d857453e1b00d761cf7d9d119be00d567a2683fbe27e00d3304d274c2ba5c00cf28bc1faf73bf0⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69235,0xd5e24ba469f5c1000d5e8fb1fcb9d45800d5ed5f2d359387a00d51de8f68cbe0e100d535e2f2e3f996b00d5438c4a100b04e00cf2944bced8c2c700d161c04539d482200d1d1141425f470d00db836ce3db31ece00d752b00718acc2900db64922a41000b800d732cecd300d71300db30666fdb8a8eb00d5f05cfc687bbf600d9cae0778ef81ef00d54c3793812d90b00d902925b112b45500d30a9b196ac162b00d31f7d5a6aa6c7800c9265815f9b0dc600d5dfc7977f6d03000d5e67712e11487800d5eadb204b0ac9a00d51c06a504aceed00d53400a15be877700d541a9f887f9e5a00cf20c5969506b1700d15d80b20d91c4b00d1ccd480f9b1b3500d919affed0266e600d7511831e13bdcc00d9040dbdab59ae800d731566eb7a12fe00d7bd4efcc6a027700d5edd8ef7df301400d7510b71cbca7e100d54a5541f91c71700d57c94b75cf89cc00d3087b4fd4a003f00cf87347d5a8021000c916185cc3ced42⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨581,76631,0xd3ce6c42aa6445d00d3d5464e5a0bf700000000000000000000d1db078eeef850700d300f8fc4a842360000000000000000000cba6256f9c4a5f700cdc19dfccfb23cb00d9edbb276ddfbfc00d5a05966564f1a100d998429cc5a673600d55101401830cf000d93409f5508995200d3d9ffa8328547e00d79437ea460a98b00d30dc25acbad92500d57d693f92ac59300cf40f48a1d1296e00cd8c1a8fbc8cffc00c5554e113fa9d4c0000000000000000000d3c8e5755cb9c0200d3cfb80eaa44e040000000000000000000d1d366501af595600d1fa2a0ed25fafa0000000000000000000cb8853cbd1770d100cdb1662d13eedb500d769780c1da429e00d59c2d0351615ef00d72c145a5a5447200d54d747602bde3400d5c63667a8ba76500d3d46c55b45f0d800d52b645d370942000d309d2212965f1900d31b76d98953f2800cf38721ffde3fc000cb1c3032411e95700c51a4cc592079ed⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨477,81935,0xd174d563da12c03000000000000000000000000000000000000cf5ccaf210ed683000000000000000000000000000000000000c95a3b28f0a5cf200d7e07a2628b245e00d38b38f5759293300d77242084035b5f00d328d4184f0915800d70078202ad2f3e00d179d65058abcb300d52eb80275611e600cf76d87c0f5156e00d1e81eeb11fa36f00cb4794fb5ef692400c9d1f48243ac5b800c14611aa8913f68000000000000000000000000000000000000d16caa57b6f7b90000000000000000000000000000000000000cf523377ddbc8db000000000000000000000000000000000000c9364667029e61100d561631e606553600d38477a32efe24a00d511952057cd56d00d3234ff7e2d89e700d37c54bda7214f900d1719ea47084cb500d1c37d864008e4600cf6c01714947be400cf6e28fef68092100cb3375de8319f5200c752e8830c7023200c10c5dd4ac69724⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨467,86201,0xd320effce92a5a900d1334bf6227810700d1a7f94398efbbb00cfb1a49297c43fb00d112bc05fd30f1c00cdf7322b7e1070200cf28b3ef483ccc300cbadba8a33116d800cb9b707a23c388e00c5e50838fe487e200c36bc1ef675273e00bb9c2f614d99e19⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨325,90113,0xcb1d46457f4cad800cb262d74804d1bc00cb2c065b9160eaf00c762b34d149990300c79f77799f364fc00c7c2172bb9469bd6abf5fac1373f16bf00c1b98b728d687d600c327d84cce0641b00d30cf55b211461800cdaa0f2776dc36300d1746ac4fe1411500cd1c516e283960c00cfbeb906b41ca9a00cb30022ff9d5e0a00cdaf4363f2917c400c7d80fc116e5c1800c9eb00b282c994200c355ca3a88fc96d00c170df06a5e555e00b920107127ab3b700cb1df8c219feb8500cb26dff11aff26b00cb2cb8d82c12f5c00c763f7d3688230500c7a0bbfff31eeff00c7c35bb20d2f3bf6abf66dba854d8a7f00c1bbdf83c9e9f5e00c32902556c46fdf00d15fe25a82697d800cdaaee37357135e00cfea4f721f46b6800cd1ce8e208d5bb000cf27aa0a374febf00cb30b4ac9487eb800cd208de43fd5a9e00c7d954476ace61a00c951545e54fe1fa00c356f443273d53000bff45553d00440100b92302a060a3094⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨441,93095,0xc74dc61a3ef227f00c757c467b95dc0d0000000000000000000c3ab6a1a907706000c3f062fc2e3e0dd0000000000000000000bd1ea5cbf19ef8900bf267a14d4669f600cf51a7beb5ec65500cb07e861d6167e200cdc487a8ebe38c300c95469a17d2fb7800cd06829f409f1a000c75eb987aaf489900c9f3f5f2a33794f00c50f30c29fc2ac700c7358afd2bad80e00bfa4cc0cd3c8a4200bded49b2c7e724000b56eb81c30cd9d10000000000000000000c74f411cccb0a9d00c759438aea768450000000000000000000c3ad84e65123bdc00c3f297cc5cd5cd60000000000000000000bd1fb29abc29a8c00bf27bd8d2e55a4700cdbac7c8726b37b00cb0901bc528ea5200cd2a9f85842c77700c955d6ae72e8f9400cb5c1b524b659d100c7603b7abd72fee00c94e52d000cebd800c510536bf32bda600c5a42b809a68df700bfa647b3c66e48700bd50ac26b321cd800b5699b0cba25927⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨450,94449,0xc38c4b2a2fe6e11000000000000000000000000000000000000c113f5f2088630c000000000000000000000000000000000000b9dea3c9c24dbd700cb90733e133ef8600c7371d32247dc9900cb08f50b5b28d2600c58c8ce1dfb42da00c930a4ec08d20d300c39585a01d05bf400c72299c00564aa500c137978a9eb82ac00c36f9e4c7b8eac400bbb4e1545016af000bb2ba36a54e699500b19cfd44bcf6243000000000000000000000000000000000000c395b8ca39028de000000000000000000000000000000000000c11c0623b7ccb57000000000000000000000000000000000000b9fd46661ffe44f00cdcd4f41ba5bc2900c73dd2f0513d3cb00cd3139891cfb7e900c5952a47b208c7e00cb5ef17c880939700c39efadc87fedae00c94ec3eddc367ec00c13fbec7bfeba2e00c5a77cf34b35d3000bbc5214a4466ca900bd592d3835ddc5100b19c1f7f1611528⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1014,94979,0xcb0c08c9ef8a34900c377648857104f600c960a5bf6c1abbd00c1dc65200c7d6b900c79237141df3e5900bfe4310f00502c400c5792287fe0d6c100bd6812075f37d1300c1c5b954672527b00b7b11901ee8a75b00b96c689841effde00adc3082bdf57bcd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨580,101173,0xbd28810dc97c9c600bd32651fa00c64b00bd38e41d4e7895200b95753be469234c00b98f5cf2762740400b9af4aa6081e00e6ab1a4d4c18f37ee800b3b3c4612636b0c00b5203511cc814fe00c5a0988ce31ef5300c11ad7ef91a676100c500e52def2f0ac00bf4f71f9294ef7900c311837ae593b4e00bd3d51195ca847000bfdb064e133cdc000b9c38d62eb5188800bd033351154911200b54b3efb5634b2200b3d6303580a045200ab45249d1764db9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨302,102309,0xb95d788bd25521700b96819cd18e8cd40000000000000000000b5ad61cb7261c7f00b5ee49726b5fb930000000000000000000af3ce0818cfb0d100b12504aac55dbb200c1eea65801619cf00bd49a1cfcbe0a8b00c12e393bbc91e5800bb83fbbbecb1fb800bf4121a6f303ed100b96f822df0773b300bd1c8b664db9b8d00b70cc3700d16fc200b9540326f0ae17600b19d6f95c4d85f400b127efe258af32000a77da964904270e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨359,102454,0xb5aa301b770813f000000000000000000000000000000000000b31caba3e728cdb000000000000000000000000000000000000abfef0d8c47c66d00bf246a370631c7800b982ab81561fd2400bd658c816f94dd600b7c835fc7a5297200bb7e2bc1e45620f00b5b3ea9c16b961f00b956bb22dad33e300b33ee4462af4e0d00b59fb2cc5f6fbe000adb52e3fdd1e52100ad55c81b8b7cd9800a3953dab06a7142⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨446,102619,0xbb5f204d472716b00b5cc016580d242700b9ac5e63f302ce800b50ea7c3cbe2a1c00b7c781e71c8dd9a00b30063a601067fd00b5913029587c89100af65aea5c305a9d00b1cbb4dd517bfda00a995e3b57ff5fc400a96a752e0dc94ec009f78fb24eb9a2c2⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,103712,0xaf11eee44bc5df100af1b017a87fce7000af20f6e32306cea00ab36464d6de70ec00ab68da653c6cff700ab85ac0acd395b56aa354b46d5f6d04500a57b9615a00591b00a5f93b739a51f9a00b7a7d61f62b549700b311777fd08dcaa00b5fe1cf90f5d9a500b13cab1c994c94400b509590c725843100af2506234f2a86700b1c2be9347bc2fe00ab97f5a1dc1f68900ade0d2f6ae2df3000a7231076439daee00a5935c567540142009d04953e2aa448e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨281,104624,0xab4308073ef1d3d00ab4cd3bf94e06790000000000000000000a783d2139189ebe00a7be6f6499e79000000000000000000000a11266935fd706e00a3004237966a5b700b3f30b6b441017500af3e6183783b82c00b32a381529dac9900ad6e8c6ed6b893800b135f6e2828e98700ab53a72371ecc1400af0c8e165a779a600a7e57bc20c4b66900ab390eebc28922900a36aeb06d7942d000a306af43e86cd570099451d6e9e9be4b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨325,104719,0xa789d935972e664000000000000000000000000000000000000a50103223b6d38a0000000000000000000000000000000000009dc0eea1137588800b126c99dba7bac400ab757555dca174300af60a887a668ce100a9af1235d62ff4e00ad70b5d3ee849ee00a792d43fd54d86f00ab433de34f21ff700a51feb0f4813da000a77eada891e0f2a009f80a908adc00b5009f3a0a733097f560095640e2cd329c64⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨421,104858,0xad6168a18a4ad9300a7bbfea8c60ffd600aba5f30f01169eb00a5ff46a9706cbe300a9b703814c3748f00a3d9d41e8b6b13a00a77a3ae485658d700a1434a2c8aa757100a3a7eadd6afba76009b67e88a2b9a685009b4e6411c14bd950091506a5aaa336b2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨295,105926,0x9ffb18ff05bbd5200a105eeaa241659100a10b70349512958009d19db0af831664009d479220ea40208009d619e631cc648c6a95355b7fc9e302000975468e9037e24b0097c3d26db3119cf00a9aa2bffd2a757900a507e7259eda6e100a7f641f71b9dbc700a32b3c2eec3a99000a5ffb24cfefb71700a10f30841ef1de000a3a9c5fbab9fc06009d7225d32f63236009fbddd637c96fce00990400eae43171800977885534474eab008dd56c960b34a5a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨260,106781,0x9d2bef1b56337c6009d34fed97889dfc000000000000000000099624383200f2980099975b0de5158dc000000000000000000091f7640ae4e39050093cfdca91016dc100a5f5c7136413b0100a1337d1c9ac83fe00a525dae126192e3009f5af4e4560821c00a32b6ea0b93eb21009d3b4f37a11c151009ffd182c6fb8d950099bab8a935ac3a6009d23de72337ae6a009546de35db42bdf0093edfeb66ef3735008b277141103ab21⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨299,106791,0x996f40fcb998e3b00000000000000000000000000000000000095d842e39476ab30000000000000000000000000000000000008f9e1bf75139f5300a328c371f7ecb80009d696c711b0717e00a15c3a1acad55b6009b9942d78d96b65009f65539584420c3009977943279ed122009d33cc076b842450097083358bd544400099671c675e8c01c00915e7825f5dc5ae00912a874983176fc00874806b112688cf⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106843,0x9f648ab7f696ce20099af06bf278342f009da1ebb7ea0d4e90097e7659e57fd87a009bab3e4996ee6170095bc2f05a81f94600996a3b2ff677f6a00932b02a3c9c22670095913e5d6163602008d4d6f1daf48c9d008d40439698229a800832206a4069ef0d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107516,0x91e3776162dbce10091f283984f650530091fc8e5e8993207008f0ff48c9b39271008f38bc9c8cde876008f4fca982f9fbe700872761967b0463d008953cd47f5b868e0089b40d905122e45009ba9624bc3eadcc00970078a3c889bf00099ee2618cbf6b8700951eb5657a742510097f16af9f1d5de10093019a68851eca800959a023b09c4f07008f5e47b42cf4e7f0091ae17bb579020c0089f1198cbd0663000894c1fb78bae15d007fa5e561d8c2b4a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107789,0x8f20ca77962bf8a008f291c312f54a4f00000000000000000008b5ae920722232c008b8b70e49e8df76000000000000000000083e1a3563239c760085d7777784acd0b0097eecf1e91942d200932a02672d85e4300971f4cc6d393fd200914d9428834acff00952337722ec238e008f2ed1f058183480091ee17fbe1a9843008bab3ebf7647025008f1d7e79f7c2b650087426e8f797bcc10085c020270419d71007d10fb5fbad83e3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107197,0x8b5935039c53c2e00000000000000000000000000000000000087bc1145429b656000000000000000000000000000000000000814a715b3b398d600951b2d3154d5d4b008f5557449b8c94d00934aafa2fdb9368008d80d13b45f343a00915260559a5c969008b60d41bc52f9b2008f22f0175ec06890087f0172b4b2414f008b527116920586b0083410dd39cd25ae008171d5684e3d5e20073c39bf20be6edb⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106999,0x913ddb9ca7f64a3008b7efd92693957e008f7315bb66c49920089af29e8157e88e008d791fba773915a0087858b85d6221c8008b3bb3f478d2e2d0083fdaccb76c761e00874c8207a607654007d9702d2e9894e800794f164b1df9d06006d0fb79b703ec56⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108217,0x836a3d07434f06300837c3fccfda7f91008386726f5d8c75b007f49af26b95e5b7007fa082c366a0c94007fcb41d55c1d23f0075051f53cf66103007935e9cee2a05cb0079a75f2c0d3fc78008d5e5d427c242da0087a42151f9ddcd7008b91f637c5a43120085ce740150efcfc008989a4740db52af00838d6544ac6eb65008732166163adb4f007fe64323524b77d00830c3ec1e96904d0079ea729adfb1a5800710718966d3c42d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110147,0x7f6c8257eb944f1007f7cccc5bf2591400000000000000000007b4cf0358d08a94007ba2d0723e5c82000000000000000000006f89607b66f01ec00753f92ab4dc37ba00896e228fbae2ce80083b3c4ed3042c7100879c0fb20b3e2780081d5979ac6c363a00858a7b6270e92fd007f879d47c1ce5cc00832f810b17c3d0e007bd7c804e56cbc8007f1ee3007292ce60075fa219811700860000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111401,0x7b719c673fbaf59000000000000000000000000000000000000776f23cf3ff633a0000000000000000000000000000000000006b95a350d55660f0085707208d454ba0007fb4679407544f000839a1890d5e6335007dd0f5e0f2ec6f400818454580197feb007b7e9105fbf94f4007f29145bb437cad0077beef19f5f33da007b1c312aa0ee5d700717e0ac6dd07bc80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112353,0x816a220eca8745f007bab5d2308d7489007f8ef3b88822d8e0079c1d77d7d1e698007d731b91fe5266e0077680ff01c4619f007b10c08d205632b0073764e768edf2fd0075cd7b934b266770067e4ee4ccd3f20e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 32977180668829175164157440809647898100265177307037752365888493

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
