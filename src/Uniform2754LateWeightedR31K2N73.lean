import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N73

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,73,31⟩
def factors := Factors.ofNum 4251 5054 4398

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33d7521f786b4c00d33d7521f786b4c00d33d7521f786b4c00d53d7521f786b4c00d53d7521f786b4c00d53d7521f786b4c00d73d7521f786b4c00d73d7521f786b4c00d73d7521f786b4c00cf8cd26a756861f00cf3d7521f786b4c00d18cd26a756861f00d13d7521f786b4c00d38cd26a756861f00d33d7521f786b4c00d58cd26a756861f00d53d7521f786b4c00d78cd26a756861f00d73d7521f786b4c00d98cd26a756861f00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨41,65538,0xd5d7bd989b4576000d5d87bfc0fb18fa0000000000000000000d7319493002135d00d734289f0517eef0000000000000000000d7558aa5a26856f00d7695a7b1f2e9a000d912ad60d64c4dc00d50aea2271001ad00d96ea6485250a6900d5646f5035bd70100d9e8fd6ff69574400d5d8fdb1ece7b2c00db4562a58d37f9400d735cb769ab5c3000dba9cb4297cb13700d7757a7c4b482a200dbcc45fec454d7500d32b12d8f908ef50000000000000000000d71ddf584a0bcbe00d71e54cdc5af3ce0000000000000000000d7721118e99a49700d7753f853e3a3720000000000000000000d79bfabc2df188000d7b46ccdb946a9f00d571c3cb869c04e00d543b2aee8a6ebb00d5ed883c9eb980c00d5b029e62ac589800d748f72a1d07ad900d71ea4d3e8d8d3300d7b53976cb9ed9600d7774452fff655300d91c36918abf4bf00d7c362cb2b90b4b00d92021e29fa1e0000d33df45010c9a91⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨51,65538,0xd73ea399e0e2eea000000000000000000000000000000000000d72091abf7589c3000000000000000000000000000000000000d52cb6106e2662700db3a13d6f10cf2100d720d11e6a2587100db561a6761d5b9300d738a614370f17400db66e369cabdd0b00d73f9ae2b08e38f00db5ecb82beb990600d724eb140ce75e100db1aadd35362dfa00d55814633516eb100d77282317d1167f00cfd896452075533000000000000000000000000000000000000d7822486c8422ac000000000000000000000000000000000000d75d3c2f4521b99000000000000000000000000000000000000d56812fe83d646a00d7abdac6a4682d200d75e476b773b9fc00d7d2a25ba9fd5e400d77b19ff471f7bd00d7ea3eb150389b600d78355a5bf7fa5100d7e03dcde1a45e800d7629a0092bb3f100d7822d43fb78b5e00d59d9600e70e51500d3e27760796be6000d114b7ec4ba41e6⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨153,68627,0xd7cf00d3fd73f3000d769100f4b190a400d7b13e21007db4900d74c3a6d502dccb00d77b9b496cb544400d71496a5c78ada600d72c037ae4eb6d300d58835bd2948d2900d5740e667c733ca00d3584fe1401ec6a00d15755ffacdfba900cd09e6959a5390c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨354,75340,0xd51832e176129f600d51d17aa2e9401100d5204e751faf58100d32aaee755ba82a00d34669e6c0a0a5700d35636d03cf993300cd3b4e4ddf1307c00cf6207d8f27e95900cfcc9d68dd5475a00db1bc741e2893c100d5e18bf89f7e13e00d9dec00729726e100d58e830037962e700d973921d0ced34800d5227f054c85aa600d7fc8d6ac1465d300d3603d91cfb4c8800d7054d4b457b61c00d106ec334c5038400d11d28baec9789900c77c95380f345d600d516054a152c21600d51aea12cdad83200d51e20ddbec8da100d327bdfc09f8d4500d34378fb74def7200d35345e4f137e4f00cd2f584488ec66800cf5c0cd4476b44e00cfc6a264324125100d788bb5a09b22d100d5de2fb568e47f300d74c7743be2490200d58bb227aa30ce400d702bbe0464a0d600d520516deb9f2c700d5638ecfd4a906a00d35d4ca683f31a300d36e39bc2e3527700d103eeb0f6c690100cd74daf0f5de6cf00c76558ba9462b49⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨528,80145,0xd1f726b1b00fb6500d1ff7f63747b4520000000000000000000cfeff26236cc5e100d10d3202157a29b0000000000000000000cb0375ce829849600cbec91c4454438400d92cc461c3a7d5800d3f2e1adaffc32600d7dbe9cb9aae23900d38207e09c178f500d7570eae4d95ff900d302a20ade7a14600d5afece28f69eb200d11b2b900a2721f00d38c8e2d810d15500cd53c82c39a7be600cd0b3f639fa14fb00c3e648ca1960e190000000000000000000d1ee351e74cbd4100d1f680eb4b1df7c0000000000000000000cfe3fbe0a23eb1b00d1071892f8e17650000000000000000000c9d7f7332e0332a00cbd33ffaf686d2600d5a204460ac249600d3eb820aa5f10d200d54c0ee26c7c6be00d37c085831bf9a500d3e00bcbf28c80b00d1fc3cd4accab6800d32f8620624290c00d114fefa14d307600d1179e3f233f75e00cd468ef9681301a00c96c51823bbf35500c38838c67b88dbd⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨490,83671,0xcf947fb308818c8000000000000000000000000000000000000cd7aa88250b3591000000000000000000000000000000000000c7cb3b48b31765100d7101cfa41a1b9200d1bc27f94692baa00d59b7e58d93c03e00d14760c9784d87800d5183f830c63d2000cf9a1ec2504ca5200d347d2e26e38bc200cd96827d57610b400d10c5ccba224cb600c98193b1084e79c00c955f4b1d05d02400c107a77802c0d16000000000000000000000000000000000000cf875592ab58d64000000000000000000000000000000000000cd69962841a751c000000000000000000000000000000000000c78f65fc89a500000d37b4d6fc39989b00d1b0f53ea69d45000d320190701221eb00d13e621caeee5ba00d189aba67734ebe00cf8ce0091b2688c00cfcef23cb52630400cd850c91cdb643400cd7cf9c9c1d5b8b00c960688488486ec00c5d5524039683d500bf9ade57ce0633a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨402,86779,0xd131e4a926aa89700cf525e2699e6e7b00cfbf447c61ae73a00cddbb23e10b7a8100cf224ba7044fe8400cd14e0143c5022400cd3ddf43df7887a00c9e4a9359c41fe300c9d0dac623610f800c5480558ce6914a00c31d021d8b42f8b00bb770ab7fd2c8e7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨271,89833,0xc94c4b7ba683d3400c95617a64b8f40900c95c86f110b5d2200c5bd9cb28b4e52400c70112b5cc521bb00c7149914fec2e4690bf2596cc8c2b87100c1429c99cb93a4600c1a82725199bb3200d12ec2dad7cd8cb00cbe03fd43b46ca200cfa5bf6540b2be200cb430ffbd20e67c00cf0087154696c0300c960e93b103a84900cbff426e74106ad00c720fcde9bb30c700c93fa248a0b22f900c1e64c05b4c7f8900c14a5c5488fafe800b9246544776642d00c94d1ee6432ac0600c956eb10e8362db00c95d5a5bad5cbf400c5bf2a6fc55f52300c701d994695a9ba00c7155ff39bcb64590bf2a7d954c8a0d500c14441332bc020700c1a9cbbe79c82f300cf7ff8163b33a3100cbe144ab874400600cf0d08146ed54fd00cb43c16beea27ec00cd48e2bea736cc900c961bca5ace171b00cb4ae1c7f05ec9d00c721c3bd38bb8c600c7a63173ba96d0300c1e7f09f14f474b00bfb0bb946af16d000b92720ab96f6000⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨386,92066,0xc5a27806afa312600c5ade40af7174e80000000000000000000c3260ddad6c0b6500c34ec6788f5c4080000000000000000000bd02ada6157c88e00bdd3304bf8f318900cd8d8fa2e3d62e600c9382faab2f83de00cd0e6cf879ba51200c799ff2ae851e4f00cb41f39083ffdd300c5b5d629387bf4b00c9407e89953d5fc00c369df0d977490900c5b21ed9c36627c00bf41490353719f100bde42763f714d4400b59d2653df9140b0000000000000000000c5adf430995500700c5b96518759fd530000000000000000000c3306bfd17f869500c359348c57d1a7f0000000000000000000bd17ed99e993fdb00bdea5dcc6bb3b5d00cfbc0d9f005b0a800c93fd00b1b14b2000cf2e0cd6c8768b200c7a40ec024a628200cd6799fc3a6f99300c5c15a8b68b01b800cb65f955cc213d200c374573f5dbc70c00c7e4e3555aafea000bf4d07683f967b000c10e62df9be4e9f00b5915bcc042307e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨788,92844,0xc30ce94d5cf8297000000000000000000000000000000000000bf99bc2c83122a6000000000000000000000000000000000000b9caa576fddca2800c9f6b3649f5304500c58960411636b4c00c953bd009942ee700c500f490080a7ff00c793a68a975f0a700c31279f818b11c200c594a41194c961900bfc5ee250dc9e8a00c3173a176d3b46f00bb73555c6fc51cb00bb3dcf84902d50c00b1c1cc17cee8b2d000000000000000000000000000000000000c31c614a2fd5c0a000000000000000000000000000000000000bfb8be4e3584936000000000000000000000000000000000000bb0cde11d7dbd0200cd18be7f99da64d00c59c83f9a396b4600cb7b77eadb2f32400c50dfc1da24481d00c9c2dad46c72b7b00c3220a16b5a709b00c7c3f601631fae700bfe582bf5e8a90b00c537e1728a9165800bb9df7de4c8795100bd62f9f920c99d600b32635f11614ac8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨865,93034,0xc960047d91152f900c309ca89eaaded800c7dabffb95d747a00c15c3512a9a4f8900c718e16f37305cf00bf75f400379ef9500c516116c0526b2300bd32f182c05c59d00c170554b0f12b1f00b7df2229291a2ff00b98e96a4987295c00af55363d73e35a4⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨537,97896,0xbbf6efaee69eb7100bd02dd497b95fac00bd07b8d90ca477400b94df5de16fd39b00b97cb612f9562ae00b99759651b30f2e00b307051a3b511fe00b5036c7ac5cd1df00b55063c067397a600c533cb038b70d8400bfa89e275cd933c00c38a84e1cc8ca5100bf07054a049b41d00c1bc149f4c9364c00bd0b0813d6eec7400bfa2a7c0fba415900b9a840b10088b7500bd0a594a9dd6a7100b57f7e5169a21ef00b54163a3ae2fc9100ad03b6588b69138⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨336,98809,0xb94d5946c2c32a900b955fc4a8d1f8900000000000000000000b5d49c7f2cc3f4b00b70749231de70ef0000000000000000000afb1baacb08f66c00b17994c5e201d7c00c1993166d1491d800bd1589b1b78b62c00c1044d73c1e1a5700bb55dd96a3dcdee00bf24d3fda323e1f00b95bfe59dc3d4ef00bd18de378a1cd8f00b71a8834f497a5300b97cfa253e4e7ca00b300a96e6f12bbd00b1c0a47988f3e4a00a94ba65ffc71741⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨391,98956,0xb5c4fb40b160a8c000000000000000000000000000000000000b3532888ac66dc4000000000000000000000000000000000000ad7c6e4af5f0f6a00bf1048833a64b1e00b96e23425bf6abe00bd5a64bd097e31900b7c38486dd6f9c500bb86e54560512f700b5cdaa0a79f2ad700b97894c43dc9d3400b373e268c74c27400b5fc78aac2b0ade00af2d527e54e9e9300af2233745f36b4f00a5870d7396ad136⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨461,99342,0xbb6ee439a56c1a100b5e7f1bb46430d900b9d060a94c805c800b52b136744a3d0800b90394b8282297a00b32db725fc54b2500b5e905d6f315b9a00afd024e01998a5000b337bfb9f561d2400ab4298e6515222200ab5b92eda7fd03400a1a3db9649c26cd⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨338,100606,0xaf6844113a63e4a00af72f1419b28e9a00af79f4562c9748700abc7f850511b33400ad04cd2976661fc00ad177ff0a7479bb90a54696a9eb092e800a74b1d163ddeb2500a7aef9d3cea47ea00b7edc59c72444f300b3430b1c7a7efc000b733b403af4d9da00b1850563930b47000b55027f6745cf8600af7ebb5015e14b900b331c2ee305485c00ad235d7531332bf00af705570e9be68600a7ec17a94c12c4c00a7a1ba9339accb0009f3d0e1a157e39b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨307,101615,0xabd5d61e5bfe6a700abe23d911aa09890000000000000000000a93b835723b9cb600a963ae864abb8b90000000000000000000a3179aee7391c9100a3e79d2346005c300b542fd291be2bbc00afa17872620ce0900b38f3ac5b8895e000adf32233a21361f00b1b30228f15b2be00abeadec08baa5a900af922ccf80555a400a97e5fbfdac9e1e00ad04a71b8177bd300a54b5a1bbcd096b00a52896f3d709cdf009ba8efb522c280c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨364,101805,0xa93b3b5ca72f89c000000000000000000000000000000000000a5c6e4f9a38b0930000000000000000000000000000000000009ff28bca40d32d000b1a75f8eb10708400ad0f6032ff4d4ee00b1059a4734e0fc500ab44d8ae24c940300af1e29414b23fd700a941658ebbd1c6a00ad0aabc215bdf2100a5f3c8e082ee67d00a95bc58dcfcd34a00a188f90342fec9700a189972fc4dd24c0097fe597cf290828⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨436,102075,0xaf194bd989b5bff00a96512aaee5e0e400ad5a71b9232c5de00a7a9c40a904b55b00ab788cc5ce324bc00a5a143769c8fbc000a958d2e71c040dc00a337f1662cf9b4600a5ac827c76ff42c009daad3cd7094a70009dde02bd1c4f8410095175ed2ffb8860⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨314,103155,0xa1f236cd4ee3bd900a3007d5c60a0e2700a30556a1e6ad669009f3524a8596232d009f6140fd788f3b9009f7a6335061df7d9097bced8ced338310099bc070175649e2009b2013d05883a9500ab7747f7dcfaa0c00a5d56174e45decd00a9c8405750f9cb600a513ac13d8af06600a7e646c4821fbf200a308a44d6c9274700a5b01abbf1fd1db009f8a56216965a3200a1ff1c4844c2ba7009b488249f7d9d59009b254620d6b6f530091acb6db2912b6a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨287,103961,0x9f465e4dc16398b009f4ef202dcf0d1a00000000000000000009baf63d81418ce9009be5996c462043d00000000000000000009580d7ed6ca6afc00974acac98bda33b00a7e9627d1bd74db00a32ec36389cd21900a727bdb0ce4fea000a1620414286006900a53b54a2b6ff03c009f54e99574b585100a31dc27d3834c0a009d04cebe0eea706009f6c8e5af61a4fd0097bf2e8e10e78660097a4464b4c4bdf8008f22a9c18a20f21⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨343,103976,0x9bb8db44bf3b32600000000000000000000000000000000000099398a832cdb7c300000000000000000000000000000000000093597cb8708f69500a5412df812bbaae009f8a9fe03b9d71700a384cccff20b484009dced8c9e1f81e200a1a1042b561f5b6009bc167d2900dbfa009f7db354a9f6ab5009957f952fcc6197009beae7ed0af61ec00950cf0b4895de7400951989c5d11b024008b61981c73a0df2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104122,0xa1ac8ecfb1e6f5c009d04f4901e1745800a102d67f4905764009b3148652f865a6009f14405e8b74a1c00992618f1519e7f6009bf1cf39068db780095b1f37013ef07c009931e1ddb5d11b60091297c2bb6fe44f0091599094923077300876c2bce86d3ae4⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104792,0x9565b07ddbd0a8c00956fa712911bd990095764d33b5761290091c03706364e3800091fb669752fb4a400930e6e0adfcf66d008b40cb5ca7d8c95008d4bcbcd30811e1008da1ab8183d2211009f1b392cc3685660099580a1cb69f4a2009d53272127a444a00978e2a553832892009b64f00471f09ee00957ab467ca20eb800993a131353cab15009318f18a6ae5e4a009573a2579e7517d008dd82291c3d3e02008d97cf718e8b19f008517c2103c29ceb⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105017,0x91d9b29aa9280ee0091e58df78408b0a00000000000000000008f3d34d2c4cbada008f62769c391d1c00000000000000000000891e2bd2fab54e70089f4204fa76a6e4009b6d337f85ba6730095bb38a38e8006a0099b552e9c7af945009500e3178bb965b0097cf77bd5b25d800091edac1cb701d7d0095a2b1a84934028008f7ad3197bb5bb100930c5d93001a561008b4a01b20ceb029008b277780b76b55e0081844b015348a9e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104447,0x8f34cc563e6f1340000000000000000000000000000000000008bb486c36c3ad9200000000000000000000000000000000000085a238f0abb34be0097cb5f4667d8314009316ec0c278610000971467e636d6d4d0091454e9238c809800952715a83e3cd6e008f3ab070708555a00930ccb3ac20925d008bdee746b564fba008f56255c94e31dd00876759b1fa4edfe0087106a6664c879a0079dae020b34eb03⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104425,0x9517374e11dfcb0008f52b43e18e69c400934f380013e97c5008d898102036d80700916237c9b360a8d008b757ca9b7029b1008f38e6dac2237be0089089a5e06aae51008b67e4d829c30ea0083096d479da11aa007f5d0cfb7a9b61c00736dc39698affa5⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105829,0x8775c84458fbeac0087870cf8b270c44008790d3fd1b27bdb008375b8e2761e0b00083cfe0453e769720083fc42af53de00e0079620ac85349000007d97941aa44dbfe007f15c79a59745bb00914b0badf8af102008b8f5403080ca70008f85a114dd369f50089c488b26ecd292008d8bd2b18ec07bb0087977d7e6d34eac008b44b55e6573fc300850c2674984f27600873cdde4803863f007f4185b9f20da8d007763aeeae0a8e4f00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107912,0x838fbe2f7024c8e0083a00d9afb07b6500000000000000000007f9280dfd24e3df007fee4bd0a6399670000000000000000000750aadf5f14ff4b0079a448416fc4f19008d7189b813b50830087ba258ade179d4008ba9d3ceff15b3a0085e98bc433c89bb0089a5eecc7b2920a0083aae4876c51d4200875522dd248b8a800811379d933d854000835fa1049a76ddf007b4c1449ec0d43c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109294,0x7faae0f159619950000000000000000000000000000000000007bcb15446d1f09c0000000000000000000000000000000000007112fdd9c49027e00898b37e67159c0f0083d6579f6312be10087c1a353cf25a25008300eec25fd15320085b7667e82eb7c6007fb877f5216e00000835ed8b1e4405f6007d116b44ca940b6007f64dc38a33d4960075f6701250624ad0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110476,0x859a697ee1ea2a3007fe6332bd66aaac0083cccdccb6ba70c007f0579d74ba9c4a0081b8217aeda9cda007bb13767b0f66a8007f4e94e32f7463e0077db5cc641d5661007b2614d346881b0006d48bf03a95c68a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 308410081693554146729303803226825502789690113995489832885107479

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N73
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
