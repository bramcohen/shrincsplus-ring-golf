import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR35K0N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,28,35⟩
def factors := Factors.ofNum 5251 9750 5926

private def p35 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53236c8adab9f500d53236c8adab9f500d53236c8adab9f500d73236c8adab9f500d73236c8adab9f500d73236c8adab9f500d93236c8adab9f500d93236c8adab9f500d93236c8adab9f500d17ec47ad91687200d13236c8adab9f500d37ec47ad91687200d33236c8adab9f500d57ec47ad91687200d53236c8adab9f500d77ec47ad91687200d73236c8adab9f500d97ec47ad91687200d93236c8adab9f500db7ec47ad91687200d9014856b0e6bd3⟩
private def g35 := p35.grid factors row 35 Table.last
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) (Suffix.last factors row) ck35

private def p34 : Recipe := ⟨599,65538,0xd5bda8656d7676400d5be4851ed27aaf0000000000000000000d71fc45a2dbbdac00d72216f280bfec20000000000000000000d73981b006f723200d74dc194ceefc3c00d9039619cc4bb6d00d3f8a893c9d20b200d95a7a28d4f01f200d550eb77538e60900d9cdc4f7ec1a52c00d5beb8c1b3b9c5b00db327d3e7d2a52f00d72399c11f93f1d00db8d5acabced6da00d759f32c787d24900db98e8b8465e0e800cf83f1a3fa735870000000000000000000d9076c14ae4a12a00d907cb4013672ed0000000000000000000d9540529e998b2200d956c8d794e69990000000000000000000d971b3e8bb136e600d989cdb455d428200d751124bbf5a29900d72a7878a8e888000d7c1dc5894be18200d78e6d067c9964e00d92ba5c8e2432ad00d9080e2917ba30f00d98d3835714abcb00d9589536df8f92100d9ff63c8304994a00d99850fa87709c400d9e92a09701c6d600d181e16f3a8ad61⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨743,65538,0xd712178c1f3e5e2000000000000000000000000000000000000d5dc97c3308da53000000000000000000000000000000000000d37d80d0d84ebb300db15103d0f0079d00d5fd0383d3bbb6600db2bb0337d1018200d7114f282dd312700db363d043be4fd500d712e251a9595a400db269b297ddc53a00d5e43174fe4f4b700d9b2500754dcdf800d3cfdd6ce75b6b500d3952a0304e44d000cb414aec9c79d5d000000000000000000000000000000000000d943ffce88768a1000000000000000000000000000000000000d919763a2d2bc20000000000000000000000000000000000000d5bf7b85c629ec700d96c2b2aed42f2800d92d0c8146451bf00d98a7f01e00200700d94334cdf71aeaf00d999206e72d074f00d944f124844587f00d985a77c6c4a82f00d91dfc18947577400d91ef9750f521ce00d710c10f61a9ab300d1fa1b955458d5000cd701a4367f8218⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨493,69825,0xd9689042f00fe1800d918b30698126ad00d9497628058492400d7f65102307af2300d9156f479afb4d700d78d8bd35f7185300d7972cec64b78f700d5f9a72ba739af700d5a62f9801478c600d332e08fde7f56700cdb6c3782d663c900c7c146d51d39e7b⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨438,77979,0xd544c3b93478f5b00d54bcc6014a0bed00d5506afdf091d3900d31c685db7bec7200d34028aeea54a1400d354878c7973d9236cb06605e4f92c1b00cddd75ba49cbc6500cf4db9d7944060f00db7fd046b6ccf4900d741ac5300feb5b00db3626c224769eb00d5fb02ad667127100d9c29390aadfab700d55390b3641f9b500d91492c407d43a400d36174b7218cd2d00d5c91b733451d7b00cf87dd425adfad700cd2603419d4578400c3bbf6c5ec32c7d00d545598a381407100d54c6231183bd0300d55100cef42ce4f00d31d1f95189ebec00d340dfe64b3498e00d3553ec3da53d0e36cb0e074748fe7d500cddfbf380a3490200cf4ede967474c5f00db00cc10b48510c00d74227fc797489900d9a0f00c99602a900d5fbcdae7f04d2e00d93013936ec819500d554268467baacd00d777d3084cb09b100d3622bee826cca800d539b6799d8656f00cf8902013b1412700cb81e4dffba239600c3bf5bd0e23b8a3⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨664,83829,0xd1d8aecfc0bd54e00d1e2e0570ae65e40000000000000000000cf81f08de666ff000cfb096eb565bda10000000000000000000c77c846d321315e00cb160a7730fa66700d952a0b43fcb08d00d5141b701c5bd3d00d7fbe6d017b3df900d3926f651c4e0ff00d7533931d664cd600d1e9f059b78676400d57ef04175282d400cfcf808909929fe00d32606432c1e8b900cbae39b373999da00c94371935b14cea00bfe260aac8435c40000000000000000000d1da743407b7e6400d1e4a9323aff0590000000000000000000cf83c0db1abd58900cfb275e8cee0b5e0000000000000000000c78540f5eab4e9f00cb18175386af21b00d7c76b6c59b20cb00d514feecc6e89e100d7574716172bc8f00d393ca11135718100d5cc4273f4bb6bb00d1ebbb9126aa27200d50562c087f9e0b00cfd168d8a36ae2d00d194873d3c8d7ac00cbb07dbf30b86ad00c7bb49b55b406d900bfe36e0252e76e0⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨706,87564,0xcf3c44a058a6930000000000000000000000000000000000000cbf5a4e37e61229000000000000000000000000000000000000c52d38ec1f926a000d5fa552260daf2600d195d2bfbc7095000d56ad92f66f8ea200d119da6d44d4f8900d3cb2393dde922b00cf4204287f42aa200d1e57c5c34af38300cd156299ef4567a00cf4fd735dcdbd2f00c776eb332b31b4a00c55e659e1ccdc7000bba14d50cd32cb3000000000000000000000000000000000000cf3e1479566af75000000000000000000000000000000000000cbf901d71bed520000000000000000000000000000000000000c5333ad10fda94d00d555871d254bbff00d197e332e9d500700d3ec291d2e0258000d11b58368a2075400d3389650eadc54400cf43d843f7bf98000d14cba854cd649000cd172229033aff600cdd0a88107bde6d00c77a2ee124a3e0900c3e5fa98209ec2e00bba398d0769bbb1⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨773,90489,0xd1cb9f70e8d85dc00cf0ec21fd52dff800d13f5de8305739300cd6911d5163776b00cf819677d537c4c00cb82787c520cad900cd7bdb57040f88500c924c7721cd277000c9c54847df06c2100c1d1e6d4bbb952d00bfb87804805575a00b700306e300e8b4⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨641,93607,0xc780548526b3b8900c78e017e095d08400c796fcd4ab6e26e00c39c3b64fafbfd600c3ef08984a04edd00c50f1b3c391c5c100bb07c812233b49b00bd868e0c0d8c80500bf0b6396b4a1b7c00cfa2b644707aaff00cb469c66cb3d9a100cf15d79d143c43600c99fcecbcf078c700cd3a65c3fd4572100c79d1b5ac712f1400cb1748b630bb3ee00c51e13542139a7c00c70ac485963189e00bf37859bb376f0f00bbe5d97fd97a85800b34d12ead0ff30800c782fdc71af4da900c790aabffd9e2a300c799a6169faf48b00c3a0b5089735b4b00c3f3823be63ea5200c511580e073937b36bb1b1a8a275c50a00bd8cd1fa19ecd4500bf0e858dbad1e1b00cf92f8eaf66878400cb48632db09fdd900cf0d431e18a52f000c9a229647ab555000cd328ab48bb473800c79fc49cbb5413200cb13d6ae303b70a00c5205025ef5683600c71184dadf4743200bf3aa792b9a71b000bbe98c6308af18000b35419471b213f6⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨595,96340,0xc38e89b28fd4f7000c39ca481a69e8540000000000000000000bfafe18001eb0c400c1041510696013f0000000000000000000b78593ace68f33500b9dae9abfacc4a900cbd0cb46af0a49800c76638e8c007a6a00cb2b6618b21fbe300c5b9cedbb14baf600c9480142896319700c3a67b289090df300c71f08b0743952c00c1219c4309bac6600c32f1c491ae795b00bb63a13784c1d8300b927ac97fc01f3a00af804cdeea0695c0000000000000000000c39b023df1838e200c3a92cce1091a3a0000000000000000000bfc4354a704be8600c10e6ce1f89535e0000000000000000036b7ecd0e4c6fe20200b9feb8fb83406f300cf88cb4983fcd9800c76f27a1487659e00cdfa0a1fdd9006d00c5c5599eb27c7bb00cd1531d092cad7a00c3b30e30a80e51900c9e523ffbd70a2f00c12c1138c06b3dd00c700280f67d4a5f00bb76200cbee7ad900bbf3be8721c08c800afa762c8d48f84a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨1203,97763,0xbfa422cc4e8f8cc000000000000000000000000000000000000bbf545d7004816d000000000000000000000000000000000000b52b84b388c651500c7e94b3bcc5665900c376c48be4a8b1300c736fe62eea7fc500c1c8405706df5d400c551291bfb1a6bc00bfb00491bf3fe7000c3279e34f98125a00bd255047231013900bf44e74a20c849900b74625d2e71c87000b53456679c97e3500ab621f70adc683a000000000000000000000000000000000000bfbd6064c6b7a80000000000000000000000000000000000000bd1050f27d875b4000000000000000000000000000000000000b58fb0ca78aa73400cb9d7fac50f723800c3889b2664e4fea00cb06d18aeb5fc6a00c1df79dfe735d3500c91cee95bd7c9bf00bfc97ab89f3a39000c5f3a636297578500bd3ba3a489500e900c31292d60d2443000b7742e2b285115700b90492e51fbdfc100abde3309ab070f6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1454,98386,0xc7a9e328d51fd9a00bf9e2406dfe8d3200c70cf15e4d80a8c00bdf7e143442115400c5210ba138e650c00bbdddd14507835b00c1f1f277cc805c800b93d20a8277c4d000bf03d4334c32eea00b3369ed0884cca100b3dbcd10fef8e3e00a7919796c0eb6b1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨873,119213,0xb9accd0ea1a211b00b9be9d5874c6aed00b9ca506999d34d800b579cb24911c29600b5c37e4e3c17d9700b5ed7c8ebb71fb236abebc1787a3deab00af4ceeb6e18b49300afc8337f16d1a2f00c50aeb462f142a600bf33e8b75f5ea9700c31618b237b6fde00bd320bb1b2366f500bfe83169f1f45e400b9d248ee7b7de5600bd55869d8597e0100b704112416be8a500b919bafc4da356600b109d2413dd055d00adf4c1af649863c00a3d79e2a7060f25⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨293,117023,0xb5abc9cbb777ef000b5bc7ffd110d83b0000000000000000000b193308d31e68f300b1e2a410fe8ea4a0000000000000000000a94197b79d5038700ab895ef0d8c5d6800bff550317370c1f00bb1d8b8ad74e5f100bf0a26e98a33aba00b921d725cbbb75300bbe0497a6280b0100b5c82f10c08813b00b961021638fe3a800b30be11fba9e92d00b54858c084dc55600ad299b3cd85006a00ab03197e7b043a3009ffc7dadae23470⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨325,115497,0xb1c16fe09236ceb000000000000000000000000000000000000add66beea7c9154000000000000000000000000000000000000a5da3950d2887ca00bbe7f9d144dc4e800b71596c856785c300bb06fd5c6e8222f00b51eb7b7578c30e00b7e5075bed908a500b1ced0bc84662ce00b56e6b67b03258300af11fccfcd4fdfe00b161318af8d5ffc00a908ea7c51b630b00a71242a6c48c08e009bc2c88411cafea⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨360,114765,0xb7ed8f7ebee102600b3175c121cfec2f00b70b7e7aaf1cb6300b12221771a24dd500b3eec2540e44f0800add3b581d4f64cc00b170945244d1b3500ab04877165182c400ad4c253b2fca76c00a35c2cc74aa3fd900a1ee5d6a88a282a009727b379289a3a3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨320,115575,0xa9a4589a033a4a100a9b4e57f98fe51500a9bfc42bcb5f63b00a56b4a5aec3e2dc00a5b4f8a7c75f79800a5def422ffd9c78369b7ea7869858788009f1ee4da6e5ecd9009f8aac8936754ee00b3fa1389538e3ce00af1b247f4eee44f00b30f3fb2e84ca1600ad21cbbbb90fe6b00afea3c45a1d778d00a9c72bfcc02bdeb00ad5bbd64681e62d00a5f9981a5cfd63800a910fc7981d3cb9009fcca2e01e14b28009d901fe487af2c7009382fcdcc9b1815⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨265,116664,0xa5a371d44d564ec00a5b37a995476be20000000000000000000a1781bbfb7dba1000a1c6625d34f104a00000000000000000009913082d2b86156009b56fe2d5d2d73f00affc15780676c9c00ab18f82eda5b7e200af0e10a9d7abb8200a91d5f0df86826c00abe63a5cf82c4ee00a5beae1b9d17e1300a95f0741a787e5900a1fac16d607234d00a534d4dbf262526009d03571f014e3110099d26b4d8681712008fb63d9bb53af84⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨295,116983,0xa1b246979d8dcd10000000000000000000000000000000000009daff55fe84db02000000000000000000000000000000000000959f26d543bea8c00abfcb2059f1a9dc00a7173455dba3db300ab0e2494b2a72ad00a51bc4fd2ad831300a7e88953d96e92300a1bf40e8880686b00a565f568b931759009dfb4a573ce6b2600a148e0d5a0a9e5e0097d15569874f3e50095f5f3c6925da60008b8a4f3151321a2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨330,117162,0xa90136195c7141600a3182edf7f2733100a710b3bf733bd5800a11c3e066ffbb1f00a3eb6610821a058009dbcd82851d9dd200a1628f01494a0770099dbb82f4eeb006009d3417b7a501c9d0093339b39503b1bb0091c69d74f8c0ce5008703f9513a6f4c1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨289,118268,0x998a6d4afe89b9800999a2b1013351f60099a481b34b460f300954b0ad091c3c9100958e4fdaf37eb8a0095b4a42b537de76368b595517b121500008dfe7243e6f14c9008f5e71e4b56c4b400a504add2953d857009f189a5dad93a1600a310d8c0a508bea009d1825efbb6859a009fe0390e54039b60099ab8cd639e5678009d4aeea21b82a1a0095ccf6b63a8e0c90097f93f732ffb30b008f98b8ac8255f1e008d709e8841239280083581dd3dee13c5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨233,119306,0x9587283226a9b0e009596488205cac6d00000000000000000009156637d06af7ec00919dcd68ce41239000000000000000000087f4cbaad3d73e0008b32ea55263e2b500a10257d907174a9009b1324dd8d16515009f0c7958664c6250099110adfd6b7217009bd7ef1a149c13f0095a0da2d189591800994c8b7d3d38fe60091cd95966c8241300951dc5ad73b4dda008bce76b2bc0fba90089b04e492071adf007f892caa4223306⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨259,119435,0x9193ec2010d5c0f0000000000000000000000000000000000008d89af75cd95df5000000000000000000000000000000000000857bce1607b81b8009d00121273486a400970f16c1038a59c009b0a61243f193a600950dcad81ca13d30097d7976517d17a20091a0180213851eb00955260b5f14812a008dce600f099be39009130e3622d579300087a287b30dadcf50085d541968150238007b67852651adadd⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨284,119416,0x990141bd6a795f200930eb26fd8ffaa200970ba3d65f0e8a900910d7565bd0c7d20093d93fa46acdd5e008d9dd3e4406117a00914f5f92e42ead50089b352553f12913008d1f3c3a2f3461100831b414eb6f5c050081b079fb52b16b00075e7ce180ac5384⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨225,120338,0x89708a85a6d9ec000897f2f5135053c3008988cd6b2bd3a25008532c912305244d00857057b5a118ba20085936ac4453068f367b4ac86e5d8c500007ddcc4e229389c4007f461173143c060009503e18597a1a72008f0ebddd823754900930b6dfc8467e35008d09c8e8367ae18008fcf1049738049c00898f5ad4f3e675c008d3a951cdbffb750085a9ac8ded255270087dd9862d8f7462007f7bbb3482ebeb6007d6ad805b0d9c9d007351e3dd2cdf922⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨176,121159,0x856ffb6e0dc061600857e174f4243b16000000000000000000081412a5cb5dcd5a008182d2e9b55ccc2000000000000000003677e93cfc6c5b345007b2294639b176ea0091013ff9bf91a95008b09c94782ecee9008f07634f168a045008903f17ab1c331a008bc8b3959b7df3e008587f2d76c7841200893e430b35c49c70081aebe8c5943ff70085108f650c71b60007bb272db04548a90079b2f8565288219006f869b61d832ace⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨207,121066,0x817f19562e76d400000000000000000000000000000000000007d74faf772b00c00000000000000000000000000000000000007575f6e89fbf337008bfec202efa7d21008706d4ffc42d50b008b063e4b121796f00850253f62b104f70087cb002be1bb4fb00818a804b6725fb60085467f5582ee767007db4755c324bf6c0081259825c96f1fa00778fe4d6f8075d60075db3d3467b0d35006b6924d4337b331⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,120851,0x89017d9130d8dfd008307e61a442cfe0008708dec2b8634b8008103e0468162af30083cfe4ae812da8f007d8c0463114974200814698ed603c6b70079a050a02728031007d17f7abfda7e3b007317c2bc66af6230071ab2506dcb76460065f4030ce56a345⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,121398,0x796045aa79e8eb600796db0271727777007976a42810e0c53007526e31e2d3a04700755faaead9a2def00757fc44e236350b0069db54e92951061006db934e4e721990006f2d5c590ee0c7d00850057115ce9ec0007f05cad2a247e470083053851e5859a0007bfd1801ffd75d3007fc0e7bce54f7e200797c91fe437c3cd007d2f22381157804007593f088b1c69750077cb6e948fc6229006f6094aca8fbec3006b85982338cb4db005bf2f7308cd8e0b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,121959,0x75520e6812cd79f00755f210c7e0c8740000000000000000000711ee17104aaa3e00715c0fe552972d70000000000000000000656b62bbef1e5650069b90db1553effc007fe862279fd8c270079f11b45108663f007defbac235becb60077e1e640e4963ce007baa1e4503da87000756824e8fb1bd40007925506125801190071845430133a22e0073e69314af909e2006b6254d0f211f6e0061c07d62731035200535362205e9a330⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121925,0x714d1959768d05e0000000000000000000000000000000000006d2f7ba390562c70000000000000000000000000000000000006166212faff7c9d007bcf5f180d3d4d40075d7b06dda92ab10079d6e594a2d12af0073ca2f79f9434e40077963710ad730210071575c7b92be1fc0075195b9fd0d3704006d69db2a9710ccb006fd6feb04a148810067007e84e745e2700577a318e1e495cb00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,122122,0x77b750069f694390071bee2c333f26580075bce7986bef4be006fafe2432b7543a00737baabe3d1971e006d3d31e619e0db8006ffb9d54f0a201e00692b830e91d852e006b767e81776a555005da0363a33cc3d00000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,123828,0x67dd7a4c3eb7e500067facf20a204e71006905b55359a1ae000631afeae74fa5940063810aeb5eef0510063b3485f1f5e17c00550124f469bf16700593a72ec46901a10059ae78e1265ee690073974b7da5f535c006d9bd2dc9ce944b00719412b529c7152006b835d66e7bdae1006f498493e70cbf300690b5dc6ce6845c006b8ee894bd9b3220063d3059e109f67a006599b24475520870059f3107c58cc9f10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,126466,0x6386ef7696d0b1200639e87dec2be66600000000000000000005d98cd50e8189c4005f28983485d398300000000000000000004f836251b30a0b90055443ff976cadcc006f643f28692f757006964e3484bf9130006d591ce27079a050067469cfb0ab1ed8006b10727250354530063ae2492aa3ad04006740365c6d7e694005f6153d6e7ab03700615f0fae939bc9e0057014f4f8d520a90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,128757,0x5f3ed9c0d1444020000000000000000000000000000000000005960f0dc3cbb4570000000000000000000000000000000000004b8f7555bc09a3b006b28664428c358a00652693560716e1a0069199db0dff9129006307c55b66660a60065b19c10adff2d8005f4f2db55f395820061f1afaca52948c0059fc19f24c7962c005d216e1fedd2f24005183a220b92a9c20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,130788,0x65d96aa1699166c005fd336f7d44194a0063b9d44d570c3b3005d99afc3006f03e00614b087dfbb4d2e0059f323c6bf732c6005d6bbcfc946b93c00553ab937baf8fb400579eb8228fe65660047dd8b1405c73870000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling26 : ℕ := 7050996805307712981549132197291905504355010588555083647261
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 7850751839172268341496962713148528729500515683964854916250
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 8712737691232945116264781885402837367202854521979528829247
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound26
end Fast.ShareR35K0N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
