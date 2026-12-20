import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,40,30⟩
def factors := Factors.ofNum 5109 9152 5740

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d51f6ed0d9a1c7600d51f6ed0d9a1c760000000000000000000d71f6ed0d9a1c7600d71f6ed0d9a1c760000000000000000000d91f6ed0d9a1c7600d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨396,65538,0xd5c58233de62852000000000000000000000000000000000000d726dbf200afdc9000000000000000000000000000000000000d754ece8a72e8d900d907d8ce72bba3500d50073a1eca6a5900d9602a24c2b601200d5566d7a11569eb00d9d561a2e31677700d5c603e9bb98a8400db37ab2dbe320e800d7287ec9964db0b00db94d3632b3676700d7610ce9d3481dc00dba5540fc65a22200d123e7573c3ed1e000000000000000000000000000000000000d7f5b5ea724b157000000000000000000000000000000000000d94607388f66e5e000000000000000000000000000000000000d9783eef8e60e8b00d7419756a756d3a00d71bdfcb28ae4c800d7ad337054373e200d77af2cce62d91900d91de7466253f7900d7f646d39f6d90b00d97b27bc5ec0ddb00d947db25688d38d00d9e91c3df85d1e500d985cab0dda577b00d9da4c5454e56ec00d313704c804d175⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨618,65538,0xd95dbdccf6e061a00d9211c0acd509d900d97b54656d48c9800d936e5ea232657800d98a607e39d9eb800d9397dc479e133b00d979e977d98e3e600d9163638c6b16ab00d91c3795619f88700d716e52ae6b6faa00d368951e65ccea600cf344ddba24af1e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨450,69568,0xd781b1c752c5b5800d7873db5f97c89900d78ae2481e6c52300d5ba2a4e98a6c2b00d5e1819260798fe00d5f7ec0a823554f00cf6b849daf8f6d500d1f3e4c9897210400d35047e475f825400dd3cd09d012624400d91498ece4c908f00dd21ca8a250dbd500d7f1978bf66912000dbe9cd93b2446a800d78d5da2d14e5a900db6a87daa3b58f300d70312bbe33e6a500d987ee5d97aed2d00d3851e3191d6a9500d3395844e26d86d00c95efeed49cfb1b00d78248ba96d747800d787d4a93d8e1bb00d78b793b627de4400d5bb094ac8fa7fa00d5e2608e90cd4ce00d5f8cb06b28911e00cf6f47d1613b4b100d1f5c6636247ff300d35138b162631ca00db8ad6f3520c29c00d914f8d126b448200db6a55ead92b3e900d7f248ac222e9c700db332e949892f3a00d78df496155feca00d9c8d9d81b6c05100d7038239fb6848d00d7ef99f810a792d00d3860efe7e41a0b00d170b15fed6c27700c965158451a3a3c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨587,77226,0xd5624d583be227d00d567d1d7382a3740000000000000000000d35ede4c601349800d37db6dd5093d860000000000000000000cd05f6f98e35ca900cf34760e4ffedf800db86a8a0c79e8ea00d748953dc8ff70d00db3ff9e2c662f2e00d707226497c31f500d9dc23b0f9dccda00d56ba00e0aca90a00d931d69e0e46b2200d392024a804542e00d7161f81ebe206500cfc4fcab8a2ccc200cde11fb94149b2f00c59577ef1ff49b10000000000000000000d56365f1d039dbc00d568ec2f9c357800000000000000000000d36015f9be446e400d37ef77aea8482a0000000000000000000cd0801749e9953c00cf35c577875633b00d9ea5b3ff713d3d00d749849dfbe4c8500d9934f98a1fd73200d707e6ddca190f800d92d0e8e4efe68300d56cbb96d7af54b00d784b1c2c1ae25800d3934894221c36400d56301d912c060b00cfc67979606cbf600cd2b7310d469fe100c56ec87e414856e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨545,82602,0xd3130d85b4562f8000000000000000000000000000000000000cff260d377433f9000000000000000000000000000000000000c9ab68347c7786700d96e51e1940068200d52c6439d62a51c00d9176ad44bb0cf400d3be1ec9fd08e2a00d77da1c6052ca0800d316f091756a74b00d5b98c7d68ccaed00d10d2fdb0d6fe8700d3580ec2c4b274d00cbb6a3da131a71800cb16eefc3418aea00c17800de04577e7000000000000000000000000000000000000d31434e93d16e7f000000000000000000000000000000000000cff4318d09af3bc000000000000000000000000000000000000c9a7fb334b7f08e00d7cdf650c04766f00d52dacc95cdd0c600d76210dda79da9600d3c0057ca09a56700d5e5594ead6ba7e00d3181a839a6d00000d51a77a8f9cb89300d10e235ad4794d500d1bb2abc70b586000cbb57247dab13bc00c96981d702a166c00c1584fef7755a8f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨613,86802,0xd56c774eb85c45900d1d1b8529b8441b00d508cb26a0aeab200d145e013933bf8000d352622cad4837e00cf756d1d04fe96e00d165ec95c4bc84700cd3893b6bd00ae900cddc86d337ffd5900c74b3e8b376b44600c563bef4f6c831000bd1057f93f37fec⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨493,90660,0xcb9bf28b6195fb100cba92959754956300cbb1d71439b96b200c7f1d70d37f28e900c9251ecf8589b9b00c93e4e1b05184d44ebfccdacb886ac7c00c32736acfa89e5a00c38dc0aa58062a500d38decc15d0d0ab00cf3a82ddb23cdee00d3119fa04b9ecf500cda08d5a226735e00d144ff9006f8e3e00cbb7c0ba7d56c6d00cf351ff3f6a6c6f00c94e4953e4cd35800cb549ffa147fd3c00c3cc81e0a8c01f100c1d95b6181175f500b95e95b145dbb7000cb9f8379688b57f00cbacba477c3eb2e00cbb5680240aec8000c7f8421cfdcfc5100c9285457687854f00c94183a2e806e8a4ebfeeb0df6a044b300c32cdbd118991c200c39365ce761560d00d36d96ae3137a4600cf3cbeef9cb09da00d1fa01e1a5d031a00cda396657976c3f00d12e2c7b5f889bc00cbbb51a8844c23c00cf22aa6274de1e400c9517edbc7bbd0d00cb497bd937cbb4900c3d22704c6cf55800c1c3b7f750235a500b96c64a9d0b2604⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨554,93658,0xc7d5242278672fd00c7e3b55b9ffeefe0000000000000000000c522a65983265a300c554173d98bdd380000000000000000000bd620200262d38c00bf7da657b956e7200cfe72899c7f1b7600cb7bef4ca68d89b00cf442779c8b6cf500c9e623459050ae700cd741897c39553600c7eddab4affa35700cb5caadf2c4184300c5751589f3bf8d400c7a2c8da34e6d1000c1147f0c77124ab00bf25302efd7c01200b5a5114f07d565b0000000000000000000c7dd87cfdf2391b00c7ec2e258dab6350000000000000000000c529c05b3282bf300c55b731c161f6ee0000000000000000000bd7f49722c3fa9000bf8c1e9896a68a200cfc09a84389937300cb819dfc7612f8100cf2c7822cdd60ae00c9edb7491d9224100cd5a9902035ada300c7f661e0af16c8000cb47a9f80ec3cdc00c57c9b33b43a64800c78feaf4d43cf4200c11c4362eb7799d00bf182b3dffe6f4000b5b671a838670ec⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨616,95072,0xc50eec6fe73e14e000000000000000000000000000000000000c16d75e4fc2dbd4000000000000000000000000000000000000bb1f5ae80984f8b00cd1971858fad9be00c7b44234de0add000cb71917669908a500c713940bb9c297e00c9a403cd4db5b2500c5158338f61218500c789dfa904b085300c19fbe2ff222efa00c3e3a012c1e056a00bd13cf3e288ec1300bb4df90bdc96a8600b1ae48cb666c42f000000000000000000000000000000000000c51c7ccc1438c33000000000000000000000000000000000000c1858140b1de0aa000000000000000000000000000000000000bb518282a7a585500cfc72595fe5ac2100c7c6c2a2a133bbc00cf2ad49ebf5bdfd00c71fb9c40580ec800cd539f1301d5eb200c52328b1a59334700cb3e7bd9aacabbd00c1b85551c6bc12000c7870e6f2ac466100bd2e2bc301be20e00bf0e0c60975dd2200b1faf70abf90c1a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1415,95664,0xcd013c17ae9346600c50824dba7bf23400cb4f993daed7f2d00c34ce4395c592f200c979f205b9c21c700c14e9b46dabc16100c75bb298928ba6500bde8f6efdeae79d00c393a564b9fcf8b00b91d6bc5d82b10300bb106af8b257e8300af090031bdffd83⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨812,112766,0xbf2d71ff684b9db00bf38ef0fc1dde2200bf407aab0db96d500bb2dc96fed231e200bb63929baf4105a00bb8238180925eaf4eb32330f285248ae00b543bc4674c9fa500b5b1f0d702d55b800c92a3fc0d389e0d00c371d1699ad401e00c749ef4a228bf3100c1880d0c6546bb500c537d0162b594fe00bf459ea8a97605900c1de572d1178b2e00bb95aa8ecd279fc00bdc410b3601220500b5f5632a0d4b02b00b535d37439ce43b00ab5a0fa2560c538⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨293,110652,0xbb446a399fde57400bb4fc4c22de653c0000000000000000000b75d4f2120fa02900b79961f78c3e1d40000000000000000000af8f14cb2ad602c00b197bad535b694000c52e9b846a0af7f00bf730e37bb0adde00c3552105561cefa00bd9181b419d754f00c14aeb080a8bb0f00bb57b237201164e00bf09976838ab98c00b7c1797247dd53300bb187f561a0e4e000b3288caa80f129000b158849015fc3d900a77357992318ec7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨325,109268,0xb76e6dbd7f55a82000000000000000000000000000000000000b3b3092b9dd5f28000000000000000000000000000000000000ad3002ad924ffd000c13ebe769663d7d00bb8633ed934f1f500bf6c77c9272f2fa00b9ad2ae4ef4c75d00bd68bfa1e726d5b00b7780cc960a10d500bb28ba071ea77dd00b3efefa24741be400b741dc58c69f05800af2042a57aaa8f500ad79442db5fcc5200a36a4518d34f812⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨366,108659,0xbd5c83d30b91dcb00b7a858df74964fc00bb90660bb1d50cd00b5d4ce13d4702d100b98d027c3f4904700b399edf0fe5f0d600b742059c106bf4b00b100ae185bcd58700b348949a17e9aa200a9cde2af8aebe7700a972d024c93e9fb009f323d14bd2c385⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨323,109435,0xaf923d6e8bc42d800afa0bee9d6cba9a00afaa45d26addf2700ab9148c20a4f98800abd9e063bbcd7b000ad019e8b6fb191b4ea33c82e4926e5ce00a595032927d9f0400a711ff02bddf4a900b98228789b899d400b3d0afd0a37499000b7b6eda12f9d7f000b1fa6388f10463900b5aa42b458a54d700afb0c36f190f0f600b34c07fc9ca41ee00ad0ebe2635f0e3600af339778eeb55c200a73dbfa36d3e2d600a5670b8d73bfbc3009b85ab6a1afc1eb⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,110340,0xabb5a971ad2f7c500abc47f5943e68d60000000000000000000a7cbfc9cdfcd1b200a90e4a8d7f8592e00000000000000000009fe12120ada03c600a300bbb6a5aadb600b5a3e6ca0c21e7000aff3a82890db6c200b3da0d035a70e2e00af0ead982ef92d800b1cbcc270d7a70700abced906d72d01e00af6d7b18ad68e3400a929316792868c500ab76e9a5352391c00a377916493f0ee400a1b1a6f86249ba00097cde052f338f75⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨299,110474,0xa7edfa83069c3b8000000000000000000000000000000000000a51d28b7f78665f0000000000000000000000000000000000009d7b3caa0aff66100b1c9df2b359faf500ad0e72c1aeaad1b00b102a5436c9c1ca00ab25bac8a89889e00adf8d219be6c64600a7fac466fdaea2e00ab96fee3950231d00a545ca96141e23800a7acf972d3adea8009f6e3f45b9379fb009df2c08c677e5080093c90f54be5b6e1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨328,110569,0xadfa196fa5d7d9b00a928b43981c087900ad1d85d9bba29c700a741c39fb1a157a00ab159e96ca91f6400a5139bd147fdab000a7b863de3c585f400a1508b67bc47caf00a3b629925007308009b25391bab81c690099f26d44d1e13c8008f8cad2aed2bedc⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,111591,0xa10e51b7e514dd200a11812691bef1c100a11e7a2aa8b07b8009d080d1bf3b599e009d37a404d64822b009d52c1acb505f5c4e93a85d5641261fb009706f82200adde0009761bd118e434dd00ab18c51fc05bba400a545654c9be8cee00a938eae9de5af3800a35b9307b7314d200a729b6d460c469f00a122d7524acd5a700a3c5db482446b0f009d63f699b7676af009f9b2699c7701f50097994a44433115f0095eec83e19a7552008d08a5f3fe173ba⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨236,112498,0x9d269d20818654e009d3095df2964199000000000000000000099309ab7cc6131600996584ed4d46a050000000000000000000914961c24fc80d2009353cd825b761a300a730be02501f8bd00a15da3d8378c35800a55178dc7b47681009f738abd81fcb6100a3410566840f0cb009d378ada46b8ad3009ff4a0eb7d6bc1a009988d75a0e989b9009bf8f47edc3034b0093ebc9a66e78ea6009331b354baaa95c00893fb9ac8566a38⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨255,112509,0x994dd6b4b02f9c7000000000000000000000000000000000000957cdcb74ee7a8d0000000000000000000000000000000000008f064e8b9b5c36000a34bbebd6b04fe8009d7a73dea84092200a1701fd961d0bce009b93bf44a05c36e009f6105bc20ffb9f00995671043d80a24009d18124720615100095b2593b49988aa009923f32ff5181af008feaed5889663e9008f639ac3f60b5020085416b017be774c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112428,0x9f6ea77528d1cf500999fda3c556df21009d970f2cc708ef40097bbdced4cfb291009b85e3276823aec009576f5e2be7ee710099317265b71d3910091c66261a870e1a00952ec146390175b008b979f5d4baf71c008b5a55d1b001c06008109e32c4cd643e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113015,0x916b8d02f0cd92700917840e20ca5a80009180bb04c153c30008d61f4ab3bbabb4008d9fedaccb785bb008dc2f67da3b8fe3008394333c25624ad00874fe7dd7881c040087c59290e2e5586009b8c2b5c829ba390095bfa12025873a20099b3667b9b819c70093d784a6962dc460097991c24c75c1c600918658267b459e50095345aab644ebf0008dd8faf4986b4b1009114f788c7c12d200890819e0114c5fa008582ad5ab097f4b00777d6c3f4214019⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113622,0x8d75a6ef8ebca17008d82b36d5d9bcf4000000000000000000089724ae3bbd637a0089b78457d31c08e00000000000000000007f444b39e8808a9008354571201bcb7c009795b57e69f857b0091c8c6fd1fa31a40095bbbeb358d105f008fdf32f24a87f9d0093a0649e9a1151b008d8bae581f49cff00913ea298f89465b0089e50127d619e20008d337764602b70c00850cf5d5640b6dd007d2fbeabb2720eb006f57b76ac212ff7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113715,0x8986ee6bf163b7d00000000000000000000000000000000000085991f4b373ffdc0000000000000000000000000000000000007b414a7070d7d8800939caa1a69351a8008dd06c9f45b9dcf0091c3282960368ee008be737b345cbe22008fa77dfe41f89a4008991b6070df830b008d43ac6a88021950085dd5c03368464400893325cf56359c7007f8c51d09a75c6c00735e2ab97ec972100000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114172,0x8fa11f98f5186a50089d4a36a349de8a008dc5084e426dee00087e748afd8a2c31008ba26b4a3a975790085870bceac760e3008931d5e4cde408c00819de0002d65d630083f4c2b8098c3d400777565fb8a1e1440000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116172,0x8133f1ed33be7a00081460677700ad1500815043293127e40007b91aa7c0e6f7b2007d0f56e36afc383007d320d114942c6f006dcd62f932d4d2200731a1a6f4c31afb007382311ca5a85b7008b986a78efe51a20085c77163deb409a0089b0c0e054172dc0083cacb6365dfcd600877bc63bf9cdfd10081573cd94fca8e00083f2c0c8b70a7e4007d47faed6c335e9007f1ba33511c2b0e0073bfba74e0d83930000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119124,0x7d0351c6e58735d007d12382d6a813020000000000000000000772d60d0cf767040077ada96646dee930000000000000000000695b89349ec43c0006f22e564cbbd8e6008774e25d3a3deec00819b4dfdce4b7bb00858008eb7a2438b007f9105c9ba50978008344341f46a34ab007d1c15d013681ff007f9a576ed9124490077fc9e29c7b61ba0079f3f8993794521006fcdaef8b9fe0450000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121630,0x77b1d9263aafc02000000000000000000000000000000000000730da67ae1f80d700000000000000000000000000000000000065665e43e81abc3008340bd5af68d6f8007d5e8e59bbccb610081430e105147a2e007b4d6e765cd7f9b007f093b5ff015b560077c6e9a5bf061f8007b479f15cff234700737a7f0143992f80075a7cd5ac5a0b8e006b5bc273594316a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123675,0x7f07a092aec69bd00791e00c48043793007d04a00bcd14a4000770a42237a828f10079a087f561ba7f500735ce212c7757250075ed9438771871c006debfb70c38359f0071362de427573140061ac6bc59e7c2e00000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 125731439049427010171719694604922262310770148048688530684290457

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
