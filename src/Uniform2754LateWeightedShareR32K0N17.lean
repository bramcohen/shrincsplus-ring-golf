import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K0N17

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,17,32⟩
def factors := Factors.ofNum 6252 12812 6959

private def p32 : Recipe := ⟨0,65537,0xd1f6f9e33a2595c00d192618294eade300d3f6f9e33a2595c00d392618294eade300d5f6f9e33a2595c00d592618294eade300d7f6f9e33a2595c00d792618294eade300d9f6f9e33a2595c00d992618294eade300dbf6f9e33a2595c00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨1499,65538,0xd911daa96e450c600d912be7b09de35100d913541b009e61800d928dc780ff5eb800d92ff93dfa7471800d93406b19b944e800d720d22dbdc889f00d79391d182fea5d00d7d1d97ae3f0cd700db7151fcc1f08b800d763e0f1afc286600dbd7231589b363700d7c3de76024dcf100dd23fac1f7ee80b00d913ba0b3c88c5a00dd5719a9b2cc24e00d9369905fe6992d00dd5f21821390d7100d7f7f722372a53b00db94dbb4815539100cf06a038f8ae63300d9130a05d12326600d913edd76cbc4f100d9148377637c7b800d92a57232c6b1c500d93173e916e9a2500d935815cb8097f600d7241ddffcc432d00d796dd83c1fa4eb00d7d5252d22ec76600db3bb48f045726f00d7652e7fb5f7e9000db9327b7d9424b000d7c5a88ea04ab6900dbf45e3b67c639e00d914e9679f66df900dd266b21373f55000d93813b11adec3a00dd2bd3b0c0d149300d7fb42d47625fc800db3e36f7e989cfe00cf32543c6dcdce1⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨1448,65538,0xd7e48b031a17ad800d7e7e112ad7a65b0000000000000000000d761fd52715c8d900d77042f478d6d470000000000000000000d1f1b3d7ca86cb200d3bda66a1ca277100dd2a2e77a66d42f00d90cd0e8d667f2f00dd2d74fd3af9e3800d90c9a6562d1c8300dd1eae46f18db4c00d7ea28d8b90ebb100dbe8bbb88b3c92400d77972c8a62372c00db36bd01b9b732700d527ff6dad2881300d314238d688812400c97ce99eb80b3a80000000000000000000d7e99d3d6509c4a00d7ecf6ceea6e9a80000000000000000000d766adb65fe6b5900d77502863b389a10000000000000000000d3056095ebb50de00d3cb30f3925d6af00dd0282c1ef84f1600d90f1b75be0e86b00dd05f81eef8d90000d90f15fef38fa1e00dbf3869554ed77a00d7ef40f8b9a23c300dbab542e2cbd5b300d77e3bfc370f81200db0fb3c4dd166d500d52f143814052a000d1c96f8c351c28700c972f30a2656ade⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨565,73033,0xd5f41677d59f78e000000000000000000000000000000000000d51546a4c7ba728000000000000000000000000000000000000cf2ef4171f00a7100dbd51cf562db91c00d79306aa5ed61a700db96bd087c10cf900d756474f9261a6900db414ac315976dd00d5f8913e42a52bf00d9b2eafad16bd9100d523674e9f2e2a500d790c9a07f2737000d11df42e5d9740300cdc7828fad8637700c503cfdbd8c3bde000000000000000000000000000000000000d5fd9f29467e8b9000000000000000000000000000000000000d51bf83f017cee4000000000000000000000000000000000000cf40190b71c86bb00db9a9643d5802ce00d7991cf67bbaa2c00db6564d223b8ab600d75bf1cbbdd5e9200db1b592bd46802100d701126e0b2248b00d981b52467e1d1600d52a3ce47122dc300d764efff9a1264100d128478146a496300cd86658c7948ff900c50e1f39636d124⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨938,80688,0xd9a8d98de359fee00d597f282c0e2cc000d94c6774bfebb5300d53552daa7b061500d7ce02a8e05bc5900d38730041679ece00d70ae7847e16bec00d16ea71b711fd5600d382ae2cff4873300cbac56f2e1c390300c933fb7184f98a000bf72d99cb430757⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨960,86752,0xcfc7ee9e70f3c6800cfd5c65223c284600cfdeddb91282e1300cd1e5756ca8a7a000cd52302a6aef57a00cd6fbad75c303a000c3489db2b709de600c7445ac771da96e00c7c8f33eb5123a000d784eb71249a51f00d33901ba0908c0c00d717b28f7c087da00d1b2a727fc99b9a00d55d5fdde2ee1ed00cfe50f5dcba333600d35d6bd0735ea5400cd8279d80e9db6500cf8f656cc2093ee00c90d0cc5315afea00c521a6e1968319e00bbad8a25f5caca300cfc9a2c6b23f9eb00cfd77a7a650e5c800cfe091e153ceb9600cd20094d96a261f00cd53e22137073f900cd716cce284822120c35da234e62f3e600c747a9e137363d300c7cc42587a6de0500d7587ec664c143800d339e18d27cb3e000d5f289db47c442500d1b3f723923015900d53914302a92e5500cfe6c3860cef0b800d33c9099fc284c400cd842bcedab59e500cf740bd57668ef000c90eb4521408d1c00c507b4c11d69f1300bbb38bd62cffa63⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨979,91414,0xcd02f10ce4a89fc00cd0ada8bdfbe9730000000000000000000c93e9053aadcc9900c9781b104351d580000000000000000000bfbd42c2d6a92a600c36c3b79ed7f01f00d3faed43610a48e00cf8f76c9b58ebc100d3595796fe8f84700cf05d99c1898d2d00d195f03935a116800cd105c2d55b9d8100cf82feba6b9dfa800c99e8517501ab9d00cbcd3a1ce43d69600c51f7d833b74c2700c148088070a374c00b7c9d707a4ec2370000000000000000000cd0504da9f8987400cd0cf364a014d820000000000000000000c9424564926ce4100c97bf2ebb0cf8e40000000000000000000bfdc191a22de62600c373bb5ab7b6aa000d3c2b00772a01ac00cf91f1c6c819b7700d3350a2e979f1af00cf079c85bf877db00d16d1680a5c22af00cd127875a67e33300cf5f35a8660dd7800c9a27306803658900cba9aef8a51bf3800c5238d4b71b6ecd00c128f3eb2eaebcb00b7d38f634ee60c1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨1038,94117,0xc92106f5ca70d2c000000000000000000000000000000000000c5757f1b47a2f72000000000000000000000000000000000000bd4eef23c6282e100d129291169bd05c00cbcebb60ed5567e00cf8968e0244ca9200cb2678d2a98fd6400cdc0bf2f853dc0700c9283ff33949bfc00cba10e58385b1d200c5af03da6fb89a200c7e6f36145b79b900bfd9cfbd394389500bd5308d413c5fce00b37815aa61153d4000000000000000000000000000000000000c924c643b38ca39000000000000000000000000000000000000c57c17b67454e73000000000000000000000000000000000000bd6774df02066fe00d108bd82723389e00cbd37d8a932fe3300cf60cd5020a0e9100cb29c087601a26500cd94494525a8ad700c92c09a2e0bf20b00cb7acd85860f2d900c5b5e5b842ea45300c7c0bf7a58870a600bfe74a0bfc3a9a100bd3445baf571c6e00b3862cf8d775626⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1123,95815,0xcd2574f37ce71c500c90216415fb9abe00cb7f941c62f453800c741d3a0097dfa400c9abb1680f20e3000c538cdd9024dc6800c77e91e23d78ff300c19e26ee2a520cd00c394bc3daf9734f00bb07a163b80f44400b904d3c2d945a5c00ada242f637c7fd2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨925,97728,0xc1165cceaff238200c1216e725cb277a00c128b38000697a500bd0be20e5e61cf500bd46725b7b71c1000bd67d0c41c1796320b1fc3771d3caa2400b5a3f14439312a800b7239473a1342f300c9611b4b629a81e00c50e9ae4a44507c00c7bf34ecf3286c700c347278785c451e00c5dc0980f84f19800c12da76c52fadac00c387e5be3e8830c00bd7cfd78e88ce7000bf4ca263a2b3aaa00b755866b1e57a1500b3a4fc68631009800ab08523b1db6d2e00c1199e5c62b603700c124b0000f7643000c12bf50db32d45900bd110df7494600300bd4b9e446655f1d00bd6cfcad06fbc7020b3255b9c238604300b5b033161b656b100b729b55c924e4f500cbdc834d633871900c510e159ceeddcf00cb2dbffa1161ba700c34a2078d9a205000c94133f9a18b7f400c130e8fa05bea6000c7086e2889b96cb00bd822961d37117d00c1c0e2c464f865100b75ba7540f71c1700b71c0ebf7f3786200ab128691c00a772⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨924,99557,0xbd0a95eb8e0bb0800bd153ed29d857730000000000000000000b901fdea0d243cf00b93e88d76df3bc60000000000000000000af54ff55db5f48700b1e4e168af01c3000c55ee4ee2829d4b00c10ac975d97363900c3b41c9301c3d0a00bf3c266b02f1de400c1c75662ed455ec00bd1cb17635d64ce00bf7656ad27c0f2100b9671959feb197f00bb631bd3f41b12d00b376194f156a83000afcbc828b97696f00a723e8d518eb0610000000000000000000bd1152c8f29ffd100bd1c0ef6a11375a0000000000000000000b90c6556931e09e00b9495a6767c13840000000000000000020afda0b607ef128100b3037465c2d579500c7d9870043c333500c10fc144459992700c7264377c124dbd00bf42955f477d93000c5333c6de810daa00bd238ebc25ff09900c1f92a47fbbda8b00b9722e440005cb300bddf36f5af52e9000b38844c16bd4e2500b3363c225a83e0900a7516d42faec1c4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1124,100441,0xb90578315943593000000000000000000000000000000000000b51870b451371bf000000000000000000000000000000000000abf7ae09f5b047700c151c55b5c7bf3700bbffa98acbf344700bfa0984310ee1c400bb2d057370eb58900bdb0f57056d380a00b90de76fce2f6cb00bb666e95776b59800b551081c182d57600b76640f915926cf00af3f585552d08ac00abd21444919479d00a1f325140e2bde1000000000000000000000000000000000000b910527f7f25630000000000000000000000000000000000000b529d7097f52cdf000000000000000000000000000000000000ad56502b0896dcc00c3c7d14ca27665500bd07d0ca5d84f1c00c319183ce0a069c00bb375830093a2ce00c12422dbb8d5ddc00b918e49300012d300bde3b30b43ffa5f00b56342244247e6400b9e3757e22d471400af608533e55538e00af3a7be4f42aaae00a333f63b6a75043⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1530,100821,0xbfb17483390fad100b7fca36a3c4948a00bf0a38c18eff35700b72b5b9727fa20f00bd12e72b24dc97b00b50c3a89c339e7800b9bfadca8ec2fdb00b141726343cfb9f00b5a9a4d108ac54800a9ef4e273bd938f00ab098b00f02a792009db5ad0589fe920⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨778,138950,0xb35db8ef9ac958200b36e995724f89ef00b379aedbc53b81500adde420d57d206500af241437a6c329400af423fc7cd4e81c20a358d2c3264d7f400a72653b4abff6aa00a79b57a0cf0996b00bf7c210ff20269e00b96e4310802b14800bd52805bde90edc00b734d3d3d4ed4a800b9f0d2846e0c7ee00b3813c0a608868600b71bfc8335ea0bf00af5564e06ca2bd700b167391bd43c94800a7e2f4e6e87d55f00a5497ad356c7d580099f92ca2e40c509⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨146,133291,0xaf344d761eca10d00af42d3ff51e59810000000000000000000a9c48b265cbfe6900ab18c3b45ed605400000000000000000209fb4104b493c60200a348c2a106196bb00bb29bd9099e2da500b51f1b3d5f6aa2500b91421a2639e44d00b1f94fc844a939a00b5a9ee9348bc68700af4d01c43040d6600b305c0b598959ec00ab3d48bc316361400ad7f3d0162e83a900a5022275261a8ce00a14a4a206a7e3eb009709c56d4fdf25a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨206,129904,0xab2224e17b933c5000000000000000000000000000000000000a5e2baa0f55724c0000000000000000000000000000000000009d345164cecf77d00b5f0d6d1838768a00afe2f84b78daed100b3d9a76c879b13800adb6436b22f666300b17ac4071a6180700ab2cc58146bda5200ade6368b6a83eba00a723ffa7825963600a97bc36b60ceda3009fa6a452345570a009d497b3dd8dc7290091b28010839132a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨253,127997,0xb1b68df32712bd000abab0458e4bc84000afa824287b0f0c600a9894f8f246537b00ad57bdbbd029d6000a71090c5d87cae600a9b7d31ed09160300a1f0d1ca906ea6500a545ab4d859b50c0099b4898dc5d287f00990de50be7708a0008bb614169e7bea6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨135,128118,0xa1b52a6a15fe3d500a1c874aa0bf4f8f00a1d51ff72aeb644009d3312d740dc305009d7953b3bd79712009da15b3b0f4710220917d55959b22861009553962b313395f0095dab845cbc10d700ad8da56906b538700a780b636794b07e00ab7e97eacfa0f7b00a55f42716f16c9d00a930a2ebbdb434400a1ddc19adc18e4600a5734d63c3a7e69009dbac1f1e41381d009fce0dd56d582d7009716b61379bd50500936ad64f225c58d00891b269f66dd506⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨100,128685,0x9d8a09e0dd965b5009d9b81c727b42a200000000000000000009919daa50165793009961562adc36b9400000000000000000208dffa085b6e80f800917f645c0af3ffb00a962d1d57296a3700a3558548833152400a75442be694c2cc00a1370e180406e3000a50f5706975cc31009da7bb27e592d1200a1527f1e8394fe7009991458210e4ecd009bdd6f7944cc8cf00932beff9956c0ce008f8e98c89b52c8e008534a13e581842f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨157,128619,0x9971477d81a33a500000000000000000000000000000000000095275bbdbf13b0a0000000000000000000000000000000000008b70aee150ff9de00a53cf5289e8c73a009f306dc7b2ac44800a3309aa188910e9009d164a86e978c68009fe954caacafc2300997e6d2d7432108009d36d291ada79060095690499ea5286f0097d360297e8b3ff008df038db8692c86008b920a7aee332a80081018e3ba1d4bc5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨193,128526,0xa11e54a4cefd141009b1216880b2cd94009f1350a7e83f9910097f55ad6d7dad96009bb9cfeb7d0dc6f009556b97c22e45770099153ef0249ce0000912e188fe8a959900938f2fdf04a7af3008907269a207c5e600874e35b10df459e007b0e4884d219095⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨56,129454,0x910f83eec927e9000911ba49dd17a1f70091239baf16f4bc5008b770171eb980c5008bcc712f9cc47e4008bfd1f67d5e8ba6207fdff198d8f3adc0083a0163b99b1c8d008520ad78192e203009d03730e896a7300095eceebb837908b0099ed94d68a339f50093bc74f7c4ff6c90097834e5f6c4633300912908e30f4ec630093cf6eb8683474a008d0e01bddced1a1008f1c8242061595f008552882c72193ea0081d16e396ec574600776b6482be97b45⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨32,130143,0x8be765954c7efbf008bfd351e734669700000000000000000008759b886111ed030087b0c719bb5e9b800000000000000000207d4719e8b37ec4f007fdc5268a45ace40097ca5e0386000130091b1d67a54afbb00095b27ed3f705a85008f865c5bf8c0e940093560ef4c0c5aa8008d063c91479a7cb008fa555e8f9140600087eb26ee665e29a008b26d8c70185de500816f57ff9857098007f034534d54471000738f192976a04ea⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨96,129864,0x87c8a00a90c356c000000000000000000000000000000000000836bdc6b65b186b00000000000000000000000000000000000079dbd346011723d0093957c315815816008d7fda7f8f1cf01009181fb8bbc8484c008b5b8406b32ed60008f330d667b526570087d8f7dafd2ff32008b82e15aefe20990083bbf38d224c67c008721ee2401ec844007d35e7c54a5c30e007b060c294c0430b006f5188969b13b2e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,129486,0x8f6bd613893e2fb00895814c9ed2887b008d5b597576746ba0087387de42777ff5008b14e5790d5d7e30083a8c0162f8554100875a1b31fe22323007f76af738b2a4660081f4334ddeb32c8007753a55196df0b50075ace9e1b875831006969d0fe7c9363e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,130004,0x7f52125eb533b01007f60760c26887dd007f6a105940adace0079dacdfafcda2cf007b208146bfd3a19007b3d64f68c05169006de3bb372b5fc2d0073002819964aad8007362336b930e988008b45feb9685865f008533453bb6b5a83008934820a42978f7008313a24c34fbc770085e2c42d5820fa1007f706c500bc4fd70083208dc1b9037d5007b4f8ccae79eca8007d65318899ecf280073a0628c79cd667006f2397348b62f15005da55765df9ac18⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,130432,0x7b29547011be1b2007b36764957cef77000000000000000000075a2fb667c115270077066b5e2600060000000000000000000069614f5b4442219006dfad5fdc73a94500871a7bc39e52e8c0081097facd552c8300850abecb4b06a84007ddbf51d462fe340081a308d9c628986007b3f8add6216af9007f0110b9a5de9ca007729515bab0268f007962942127ac400006f9dc05aed8e1c50063a9c493046538e00537689259a106a2⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,130174,0x770edc736322350000000000000000000000000000000000000719fb97ff2124fc000000000000000000000000000000000000655b16c4c5234350081e9c689bdc32c7007bccb8dbf872f24007fd00ac0b6d110500799ee7b19bcaef6007d6f24c25961e2a0077188b4d3e9414e0079c8ac1a2a7a92f00730081bf3414234007547bb84a158df3006b269349bc008d90057bd222d41287f000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,130068,0x7daaaf0db1553da00779184711effcb9007b9420be1edf1b30075691cb9b7dd0c100793e06e81791a6e0071e1dc4ba42a8ea007581a1aac573c61006d8beb6448f3c87006ff801fdc19d7c7006193616a61842190000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,131399,0x6d53c42b088e817006d6a0b9d650fe87006d76a8ecc3a3bf600676be08cb50bc9a0067f2c5b6e08acca00691a9784f8931f60057f26f0f1222d45005d30c13d9c0563f005da13385c8e20fc00796ef057f2b05e6007357bece94d66f3007755fcb0073923a00712e6f1b344f03c007502eb8e91d20e6006d7f414fab5509000711f7c9a8f1057800692f91d40b523d1006b0a28e9b79bfc9005de3adc9b27e4c20000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,133486,0x690be37bd82eb3800691d367e9dc0aaf000000000000000000061f7f9c20e5833c00637500cfbd976da0000000000000000000537771055214fe200593a40f0f3f192400752decc224b1615006f18dce0f1fd4a20073148c293ee9525006be48761e397195006f996ade695b605006928a9f36154631006bbf9a7a4c9081f0063bf75496b68bec0065b9b689af540c80059f2c128c9a1bde0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,135256,0x63a7d99312905a10000000000000000000000000000000000005da0ec9bd85a1fd0000000000000000000000000000000000004f8324be8dc7908006fdf702e8fb25b30069bb5d665e26596006db0e4f84331c70006778471b6cb0993006b3a57b0449224c0063bf254a337260c006750f86499d599e005f356f171daeb450061601cff8e88b3e005577aedcc18751e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,137043,0x6b7098f207ea21d006552d89bfd66b76006947aa59c5a910000631a39a6402d2430065cfd46c337da89005f41768822e7d7b0061db4e0830d4c5a0059691fbe3643021005beaedc5a35cac0004bced23a84a6b6b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling10 : ℕ := 2721625054620479111073332194896139733912414678215594868736
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 3505327329514099295354756267897982157350599334897122095488
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 4425395320209721127205411286018111700626439837766037388688
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 5493535776371145604346043578673276802049128167782268623766
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 6721767946230901236764215698565936810925011293492757174409
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 8122454169277650550734674398812986176878444382432608579811
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 9708335858340033726839126856730741442767917443258368984127
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 11492574767155585086156583378054883595782024235710185725068
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

#print axioms bound10
end Fast.ShareR32K0N17
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
