import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,40,28⟩
def factors := Factors.ofNum 5109 9152 5740

private def p28 : Recipe := ⟨0,65537,0xd1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨343,65538,0xd7a72ae42b0421900d7a8705df3f928b00d7a94621517587d00d7ddc9aceb2532700d7e7f2f13bff0aa00d7edbd1bd31007a00d72c7c1fe4188e400d77e7408d93138700d7aaf1134deb4e900db14b36f901165f00d70b0ac8481707400db644180ee97e1800d7569b1af7565f200dbc08b192a1ffc800d7a9d7c3fafabea00dd0f359c0d5cf0d00d7f169a368d042d00dd28368bb50474800d7c62b4360728cc00dbaa217796f511100d121592cb7dc67400d7a8243118d8ff800d7a969aae1ce06a00d7aa3f6e3f4a65d00d7defda6a733a1a00d7e926eaf80d79c00d7eef1158f1e76e00d72ddcfd0eae0df00d77fd4e603c6b8300d7ac51f07880ce400d951ca078a5106000d70b9ddb9ef49f800d9b33f18011522a00d7575ce5738d4ef00db12401bdb8291500d7aad110e8cf9ca00db4be279e38173000d7f29d9d24deb2000db6877bc620638900d7c78c208b080c700d9e0c856de3060100d12c08365d321da⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨481,65538,0xd7a74960411a45d00d7a9dab40af42e20000000000000000000d749253a8b7fa7600d7546a867aec7a30000000000000000000d353af93d4d66d700d3fd45841b6c61600dbeaed96523182000d7bcbce68f00f5700dbf9ecf4f8c6c6f00d7c5cae152fd80300dbee44d2578d98900d7ab9be610c761200dbb6bc424e0dbf500d75ba943a74c7ff00db2d54a384f943200d53bc8060eaa30900d550681c792758400cd427f2c800ea4d0000000000000000000d7a950bd003a02e00d7abe381c0c034c0000000000000000000d74ab278174358a00d755fdf038962580000000000000000000d35484037f9658400d3fe86a3ecb6c3900db2fb5d6bc143f700d7bec50ef19e0cb00db399f5164b6b6300d7c7ea860b45b6b00db330fe7e349bbf00d7ada5af25e972f00db1167962125cf700d75d4098212119a00d9774b12eb23a1b00d53c89d8459bc4200d38f7367ae7cb6500cbfd2d3f7cd8844⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨305,71695,0xd5ec9f8be3afce5000000000000000000000000000000000000d5286727de71591000000000000000000000000000000000000d105d767df26e9b00dbad6513ee7fa9900d77346904e332ff00db7ccc6ac161ce100d7434b664c3adcd00db36c9a50f1710400d5f077b70a233d100d9baf57c5b061eb00d534d23a0bc4d2e00d7c7a20c7dd3b0b00d1858733de5abf600d17a07469b7c82000c7eded9e690ba27000000000000000000000000000000000000d5eeb2f7b67277e000000000000000000000000000000000000d5282cc67af52bf000000000000000000000000000000000000cff3fc59c9fa4ec00db0c1db3656115b00d77597bc5c9766500d9dd367f0629b5500d7452205a283f9600d986bbc6ea3b86e00d5f28f83811f3dc00d917c4311d087dc00d534a42aa67c37900d7206250b979f1600d179ff4f773422200cfc8de1de048bcb00c7ae86824f443f4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨412,78943,0xd9330bcacd29f8c00d59929a9070918b00d7ee1882345b9d900d53eff892f3c53200d7665c16b433a8a00d3a7315ea384d6f00d5bc40c5d0a7aae00d1b2c2c40ee486100d378315ad48d49100cd74f1c9f0f861c00cb99ee0abd3f4f300c37d448ee79a597⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨437,84537,0xd11b32a92edbd5a00d122af7a228604200d1279a631ca413c00cda4e10fc9def1f00cde25b6619914a000cf02b171be679df4ec5d66bb7928e41600c9414c7cadd070500c9b4bf130d6879800d7ad2ca3e57e04c00d35ccad053cc9e900d73e8089320b97400d1f6273630ab26b00d5a1d1bf47ba0d600d12af412fba9c6e00d3c62e30fda0fb300cf0dceab04ebc6d00d13d68d5e09cd2200c9fb66ba566530600c90d62c084c4b4000bfa8ec58b9f184a00d11ba730687e76100d12324015c28a4900d1280eea5646b4300cda5d6a989b64a600cde350ffd968a2600cf032c3e9e534a24ec5ddefb85eba76900c942834ed68bd0300c9b5f5e53623d9800d70f0d51b1a43a200d35d43685c4684800d5947b2c844bb9600d1f6d956f12a44400d50a80f080c04c100d12b689a354c67600d3241ec4483fb4200cf0e4977e4d773000cf9ecb14a85b05400c9fc9d8c7f2090700c75980dc4563b0b00bfacb77f406f664⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨530,88493,0xcd7427ffe4a433600cd7d8fc509663090000000000000000000cb132ec919ee87d00cb388f19583f8410000000000000000000c36973ac82caa2a00c597a8fa52a97c000d53aef7ec48e11a00cff6b8992ee2f3400d3be3b6d600c41300cf58befb26167e300d31672308d01e0200cd841844d8c9b8000d12350930f5873600cb5167339364f3500cd9c7e310fb04ee00c72b3e07b7aeff600c53eff1d4fde4fc00bbddc56434a3ebb0000000000000000000cd754371592fb5a00cd7eade8563b7cc0000000000000000000cb141399b10c32c00cb397dc23e8c7f40000000000000000000c36a6eb6f065c5f00c598d1bdac1b40600d38f165eaeacd0e00cff81f089a5094c00d31c53b74341cc200cf59b7dc721070e00d1644093b12d9a200cd85383e2236fa700cf7741420a0362a00cb525c1bc5f640d00cd0c40b758d637200c72befb53c83bf400c39f6ddd091e9a200bbd1ff2c439a1e7⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨571,90679,0xc9dd7e239ade2cb000000000000000000000000000000000000c76bcbad4a8680b000000000000000000000000000000000000c12651a9c120aaf00d1a5839f954882700cd4d1f3706a4dfd00d1237a480cf6de000cbbda2d94f2ba0100cf6260bc540297800c9e7179b73a3f8400cd68d4115648e2900c794a118186a60500c9e9e5edaea6c3a00c324374a394bd0f00c1693f38fe30ffb00b7df5ad194ded00000000000000000000000000000000000000c9df59d61af196b000000000000000000000000000000000000c76d0dcd7a4224e000000000000000000000000000000000000c12588c99cbd6b600d10b888460ac02300cd4e7aab44da39f00cf741ae2a5b143400cbbf6bcc8cbee4e00cdc61f14616a37600c9e8f8d72f134c800cbd16ac1777370e00c795f5edb81a73f00c93eeb4db49409300c3243f499feea2700bfd9fb282735e1800b7c1ef3003e1d72⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨612,92216,0xcd53fcb7e896d8400c9a6112f9fa5fcb00cbd02fa54c50d0900c91453302e2d08200cb13b1df4132b8f00c72320064fa93f000c90e036b6513c3f00c3bbc34245aef5900c54ee901f31c20800bdcaded9207df7900bbe1f281c5a506300b36d7ae8754292a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨456,94114,0xc32d5ab6d05c50f00c337a7f794aa2d600c33e6c0a1940b8000bf5f18a40d29f6400bf9dd8d8fd3dc4600bfc19a03738b4b24eb747b592932513700b9997ab2f25946b00bb13c350e18a0d100cb449f606a1ca5a00c5f950b7932bcaa00c9ada3f59d09f8d00c5414e0e36b0ee900c7e8786a45b4f3c00c3430816b6fbd3c00c5bd60746a6845a00bfd84a48c96e87700c1dd94909731a3600bb3f3ad4aa2cbc300b94cdbcb0d71b7b00afeb85721bc522e00c3335407f6ed5f900c33da148bb3b3c000c344655b3fd1c6c00bf69644dc09056600bfa82482b0a424700bfcbe5ad26f1ab34eb77e0621a5c1c3400b9ab3ad660cca3200bb1ca36298c3bb400cd85c4dc636825500c700bba54a8438700cd01ee5e83b6ecb00c5469e81837728d00cb253fca4cb912200c3490167dd8ce2600c90b60d7e3a179600bfe295f27cd4e7900c51eb6208dc49cc00bb481ae661666a600bb8fa866ed4469e00b10b42de92fae6d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨817,95684,0xbf4f14beb37669200bf59fad6e7577d50000000000000000000bb978549748987800bbdd87181cb7d7e0000000000000000000b3f3075f385003100b70968428d938aa00c7711a588a342ff00c31d4d8c7f26bda00c5e0c6d5b07857100c164f8922f25e1d00c50d92836218a5100bf6193e115392b000c1eeda53b09e1c200bd06202e2e614e400bf24b1a098b11f000b78022ef46d8b7c00b5950f9f5b0679400ad24cd2e8208ed20000000000000000000bf5d7ec4e41a07600bf68883a9f102e00000000000000000000bbb1189e001167e00bbf7edba0f91ebc0000000000000000000b53f3f2393a2fae00b7268abb2fad87d00c9bb2d020ef068f00c32718be780b2d000c920a15e69613eb00c171eaf4aaa371b00c743abca7fe857200bf70395ce88832300c52914b21e17eb800bd13968a05c94a500c15f6ec63355aa900b79ef1b6188fc3d00b7e659a1f5eae5e00ad70c0f9cf26e2e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨915,96175,0xbb7ead96a6f9b28000000000000000000000000000000000000b7fee5496593acd000000000000000000000000000000000000b1938ce6f4027d800c399e1d1ecb8bb300bf3c23aa6f33b1000c30a0e3dfa94e0a00bd8ab71096b2c4800c12ab682180547100bb8849663467ea000bf152e788779c9e00b922f1cbf7f409c00bb518d6cc24fb3000b37ffc38886af9900b1d1a65984a6d5f00a925c3e91cc81ae000000000000000000000000000000000000bb9a0ffa267d2b9000000000000000000000000000000000000b918eef65b07517000000000000000000000000000000000000b308e67a14c4ae800c5ec23836d9a4de00bf4e01d7e28c96c00c53f72d9aabe81500bda2b9a04a4ddb400c366a8e2739756000bba3f3f8ecd574600c14cceabf7a9dab00b93d608290330e600bd954b2e75ce71a00b3bf375b30a029600b5178c8dddd2e8b00a9912142bf0dd9d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1071,96247,0xc3106894c9c8c3200bb7b866331804c100c16146d4327822a00b9dcac736d3dbcb00bf8b575ed8c2a0d00b7ddd0973b36f9100bd69b879e81f4fb00b55df8df2c3a75900b9a24be322b05ff00afa78207798c82b00b117c0b4485578e00a57d0b685761c2b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨607,113451,0xb5b2fae8bc3833300b5c362b80aecab500b5ce2908ab6515000b1b58c5091287aa00b301455255a9fbc00b31734a8e652ad54ea99198531b886be00abd6c3c68b6b38c00ad3d24cd780708200bfb97d05eb4e6da00bb0cb4071dd071900bde593cb13147fa00b91b5e09674cb5a00bbc90365655f99b00b5d580415fab4b700b95e21ef23f557900b3251ff3b5e36fd00b54da5e5b2c972400ad6f2eb25a2d4bc00abb73cacdd751de00a1e29bad1a96520⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨289,111206,0xb1d7ee52943afcb00b1e83f93b7429010000000000000000000adfe7bb4142811000af2a760703d43460000000000000000000a71c690a8c3a9f300a928961bbdd7b9100bbc0218f45e362c00b70f28af258c61100b9f6ed1e0917e3b00b52440f1277c97600b7e67a2d7667a6e00b1f3a3d925f19f700b586357de3a29e500af474c22630cc8500b19d83c0af5638700a9b1351f88e283200a7f326b944dff10009f0daa6743ea93e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨311,109762,0xaf0c7747dddf238000000000000000000000000000000000000ab3f2b88a1a2f14000000000000000000000000000000000000a3b7e9c32f1627d00b7db8302732691200b31f58da2749ef900b70ec10580d5fe300b13ae20c1f8282e00b50b3850889485a00af136cae4c16ce600b1b6d4cf427357a00ab6b2f32b1c216a00addbaa8932c0faf00a5a4f2beb1fdf9a00a51826fe8ab8caf009b09f6ac36bfaee⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨343,109159,0xb505e5ab11f7fc600af3aebfc1cfb44c00b32b98da19e90e100ad5a851a07dd69500b12804960e336a300ab2e2ed7c5d265d00addec36f3964be400a779dac4fbeb56b00a9e6f58f277f8db00a151b1c4216b09f00a1174da625be0770095ca3ed3b0134f5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,109965,0xa72a92d28f50ea700a735443f3ad9d2900a73c4a1bee1358000a32949df7792d7600a35eb834711d8d200a37d29ee88dd7f64e99e21a8e5f50ea1009d2d35d638e6ff3009d95bef95d0059700b1242cb9aa3b53c00ab5b68d18a7bab400af4a9988e0a354000a978f33af64032000ad3fcc21126355e00a74112fb0314b1b00a9f06b2b962a77300a3907b8d2954ab200a5ca74e13789db8009dd5b903474a5b0009d155025e92c7c70093301054cdafc1d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨248,110874,0xa346adc23e82f6800a351a99aec7f53300000000000000000009f5768b9636cf9f009f92e2a4d33311300000000000000000009774e478cf003a7009983c3afbbc540e00ad3f40f031d9c5b00a777ad72cd09ccf00ab66cac712e93bd00a59541746927b7600a95aa0567e4a67200a359532456401d000a7129f69b1842fc009fba95c20825d0c00a319890f8fb24d5009b193ec63ac33ea009955ff9722b2812008f6de5417b6d997⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨268,110966,0x9f72ed7ebd1868b0000000000000000000000000000000000009bad3e7206839d2000000000000000000000000000000000000952882ef4b094a400a95d72f113e562700a3989f65312e4e400a7892f7add1a35b00a1ba1601db928bf00a57e7354c440ef6009f7c700ee1e68c900a333c0d9c45ee83009be96a484e75e24009f452e2e77b06000097176681e5d23b200958c951233df99f008b6f0aa6cd2b748⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,110977,0xa583b1cb394e44b009fc26b7d923bc6a00a3b407c4dea3478009de70c35248f6f400a1a71882b64f69e009ba0d60e6b920bf009f4fa80a95377ed0097ff3cd735c6fd4009b5053c6f30d8780091cc33d7c6249870091813e8fb5ae57d00872c2b6d7dd6d45⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111635,0x9793cfabe509d1c0097a1eeb671fcacb0097ab5b359e09c2b00938cd126be686e50093d28b36f4740590093f9f6396e37af90089c58b22b79a387008d7a8939e974ce5008dff6182c3dfd4300a1a3994ed0a0353009be58211bc4e9ba009fd2ce6af3d9bfc009b02d55793b08f8009dbbe42c37f6e9a0097b198d721ecb1d009b524fcc7a0aa960095095df776436dc00973257b856ca688008f29d18df398f7d008baa098e56f824b007da90856c2463b4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112300,0x939e54a123186300093acd43c3d77dc600000000000000000008f9e0e4b3185475008febd53d6497ab70000000000000000000856b20040cb73bd00897f4aac394817e009dadc960a25352f0097ef69aeaa928a4009bdb8cf82ec70c1009706dc0c9e530ea0099c33fefe8b60d80093b6ce9a5b6b79800975ce5b7af7bac300910f78c923fb6950093537f0ba73f25c008b2f1dae0be4fe600834ae50ecccca9600757ab421603a64a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112433,0x8fb0ad385d9d6e10000000000000000000000000000000000008bc8c849e53cc9c0000000000000000000000000000000000008167aa7277f44190099b4b650124db340093f71db984be79d0097e2d37bb4d6a1600930ad7ca57d0a240095ca24aa3429ca6008fbca43ff8f467c009361bfa16b876fc008d0aad73525a7c8008f52c38fc0d84370085be4e823ebb44c007978d22ba597aad00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112901,0x95b8bb2c22b8172008ffad87fcb079080093e40310f7e2f94008f0a6a6e21a73620091c3dfa85390a17008bb017aa072fdd6008f4dbabc35c8b9c0087cdad6b09b6728008b13e51491f2da5007da1ff449fc532e0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114877,0x8753bd25ccab92a008767b786339f7e4008773074d033a35e0081bf8eb49bd718000832e6db9f159a81008355264186e01bc0075023f52f3a384f00793bcc37da893a50079b0519456f32f60091aed4a75dde599008bebc711e38ce27008fcd9daee4e5eaf0089f4e5ac294855b008d9987f8c4ae88b00877abc6c9c9543a008b0fc48b77bf16c00836d9c83bfaf89400853815934163b780079f53481ad595980000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117786,0x831dcc092b5974300832e3f46dc46ee800000000000000000007d4f4b4de9cbbb2007dde5a3e6017bef00000000000000000006f850bb4453c218007545a40838f644e008d88cd99425ede00087bb846198475d7008b991f9fbe63db20085b5493abe8315900895d36849854f5e008339239acfe75630085bec34ea2ec6ec007f1b3366a1057e0008112bf97715864000770269dc9a0653a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120256,0x7dddac820b09b24000000000000000000000000000000000000792b93e650cc0c50000000000000000000000000000000000006b912bfa89f55710089517c1d5727fac008379962cbbf1633008757c950143dad800816b32a2527322d00851d65646faae93007df4e976737c22300816451fb10fae650079a4eaec846703d007bd147e6dd494f70071854bc95ccb0d60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122276,0x851518d0971cce7007f33bb1cdd84df70083150e97b4211c2007d21b80edc8962e007fbfb55c82ad94100797fb71e9c10ae6007d0c16bf56519b30075110e6ca72c6720077544305d781bcb0067df97777e03ebb0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1080027569023812594272697117039825754192705109275598741616077010

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
