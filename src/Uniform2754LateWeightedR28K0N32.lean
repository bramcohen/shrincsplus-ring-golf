import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,32,28⟩
def factors := Factors.ofNum 5351 10066 6042

private def p28 : Recipe := ⟨0,65537,0xd18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨512,65538,0xd7c5c1b419ebe4500d7c727af23c257600d7c812cbaa867d900d7f9fedc9a86e0600d90295f504944d200d905c50d2abb9a100d7286c11c77373400d782939e7a2bf2f00d7b3821216dd18400db2b911b61906c600d720f70d137fc7000db809461985af9500d771874f77225dc00dbe1d8913af612900d7c8b2f9b4c073000dd20ca0301c09f100d907ca47f41b62e00dd3559e3002c17900d7d1745d012c23600dba2cf75164cac200cfd3b78c2e6e95400d7c75f306d0bfc200d7c8c52b76e26f300d7c9b047fda695600d7fbfc645a9e31900d90394b8e49ff5c00d906c3d10ac742b00d72aac724adef6a00d784d3fefd9776400d7b5c2729a489bb00d992469e329c73b00d721e93e806ef0b00db027060a9db3cf00d772c8025bc1d2100db44244911aeec500d7ca507607e08ad00db84e78b81548a500d908c90bd4270b800db9e57ca715e5c400d7d3b4bd8497a6b00db03775c59b2b6b00cff515fb600deb0⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨673,65538,0xd7b49795e20390500d7b75948da47d7e0000000000000000000d74d0d1164b162b00d7590e6b91696990000000000000000000d3333116a288c0000d3e33816358706d00dd01d85ae6cb04a00d7d277b2ef7d5dc00dd0828256eddf0100d7d8e873e71b78400dbffdeda853a79f00d7b93b924b2dfbd00dbc0addc593d83100d760c6df68e2cbb00db2caa3bcc8f45500d531a675a83ea2b00d5069ab2d9df7be00cbc31c907ba05ba0000000000000000000d7b81a25ef22c1200d7bade3cdc579b10000000000000000000d75022933799b5a00d75c2e23bf0727a0000000000000000000d339eb116abb10600d3eaa399ac4cf5f00db5f00d265ed58000d7d5ca1d9a7df7500db685c4e317a2fe00d7dc6f0979d0f7500db5df13fff63a5b00d7bcc227394a4b000db33bcc18f6529b00d763ed12903bacd00d99c3cd7bccf62800d535928adffef1100d356a0f613b8a5100cb7f429a1d5dcf1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨375,72109,0xd5e84b0c9e2d1b4000000000000000000000000000000000000d51df39ee6abee5000000000000000000000000000000000000cfb5adc8c6a093900dbb3e30a5cc623900d7781e08af5d92600db7fc121ee0c5e900d744e10bd319f6400db35df3f5331f6e00d5ec47a85fcf24600d9b21b36ae158a500d52abba1a37deeb00d7ae1b30d28530000d15b18ee93e039100d109430ccad186600c7429b7c33ae08c000000000000000000000000000000000000d5ee3412ee13076000000000000000000000000000000000000d5214a2ab7dcdf6000000000000000000000000000000000000cfb35f94e74d1af00db2b7934ff5f3c300d77c697e1dcea7000db089e31930ac9b00d748b29be5b72e200d9acca0dfff015e00d5f2383c4b9f58600d92ddc7cbfb730d00d52e29ed0a9854500d72bef14d7d8e4c00d15af849e2a3b7900cf61db353c0112e00c72e387473958f8⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨480,79464,0xd94b9a460195ea600d5945f22bbc84c800d9084604688773e00d53871ed35e616b00d779c694cdb4ccd00d3982d72c99c42a00d5c9226d64ba4c900d1974be1600ffef00d36f4f89bb67e6300cd3913a9600dbfa00cb2a82162c6755300c1ef0192570ed85⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨535,85248,0xd10531dbd1bf24000d10c6aaa0e06dad00d11128e82bdaa6000cd70dce5fdb9f4700cdaa75064fe023800cdcb4606d2317973ec5552f845b23a9400c902546db69213d00c9633eb46b0edd700d79b1e9b768f99f00d34d0d2687002dc00d72e0286aed866000d1d9ed5d566074e00d5860105d0c9ed600d11464298c7172200d39cf9c530ca8b800cde01900529790d00d10feb502384f8400c99e8eccdebe2e600c76aea571ba415000bf0f85da83e2e8200d105e070a77f9c000d10d193ee3c752c00d111d77d019b1e100cd724435c3aecb000cdabdc5615d4fa000cdccad5698264fe3ec55f701f0a7bc5b00c903f97f3657c6100c964e3c5ead48fa00d71dc02f2eddbca00d34dc43324fd15100d5a6310b32b274e00d1dafad77ee8a3200d511ea81b70085b00d11512be6231ea300d324b3e314da0aa00cde18050188c67500cf88d332780dd5b00c9a033de5e83e0800c7018ad88c76b3b00bf12248341bd315⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨624,89418,0xcd47c4d03011fba00cd50906141718f60000000000000000000c9cb5a2b03237fb00cb07ac0258e0a7f0000000000000000000c1f726f5bab123a00c53aac07318a1c200d522427056ba6ae00cfcd6dd56ffae7900d3962a7dfa70f6e00cf37f04407b4a5600d1f17950fe5555100cd56ad51dfbc19000cff9e48a25841f500cb1e4cbfc18d49500cd5482432d0000900c5d8b7707d6cc7c00c3a1dcfd6cd66d100bb3205961f876d80000000000000000000cd497feb862552000cd524f861c419ca0000000000000000000c9ce71a313b3b0000cb09462592358980000000000000000000c301de72018e0d200c53dbeb17f0c98000d394da5609fa8ae00cfcf8634429a89c00d31cef4e947ff1600cf3969272329bb900d15e7c54db9649600cd586f36dba1b5100cf67119bc855d1f00cb1ff006bd5592c00cbe8f67af3516a500c5dc197ad56c15000c32c2946a43646900bb337fec2099923⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨663,91739,0xc992a8ef34fa44c000000000000000000000000000000000000c724771fead5173000000000000000000000000000000000000bf90ef415dcc82400d1745e29209588200cd24e870823887b00cffc0a2ea932bb300cb81dc3fbcfbabf00cf2edf206fb97c000c99b51538c198c000cd2c085f62f320800c7488e942bbe57200c98570f3b6abac100c1b54af58fb432000bfd04ad60c54dad00b71a04fe68aab13000000000000000000000000000000000000c995de1c66ec164000000000000000000000000000000000000c727389161e79d5000000000000000000000000000000000000bf9a2f61420a4b800d1042904e7e0fee00cd26fd29b13c8ab00cf651097bb8eb4100cb84b2e2acaba5900cdab7290692f71e00c99e8f1675644b600cbaa679c9cae84000c74b6e7eb98139c00c917b946aefaf5f00c1ba6da184918b700bf4f49c51d4edc500b71c7dc9c7f64c2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨722,93297,0xcd3cb1a994cc39600c965240bac941b500cbaaa5f2e49e35900c7ccc90452beb3c00c9f127913ffa1be00c5d9fb5f69ea7f100c7d9bb2ba126eac00c35ac96deb3545a00c517c22b6c91e7300bd3a9bf934371bd00bb3eb666dd67ee200b199c47203fc376⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨533,95189,0xc1d46458064556300c1e52a10dfb796500c1f02e0f4c3f96200bf01ffc4eadbbf000bf3309730d8f61a00bf4efa5d7a3a9643eb593c14712d681500b90eb8e592da27200b9701c9da99538c00cb08df62dc280ce00c59a61a717244fd00c959f00ae6ba6f000c50102c303748ab00c781a43326be6fc00c1f7af4d7c2d17700c555212b82c8c6e00bf60b5595622b2200c1561a41fb8bc0e00b9abb709137070200b7844d093b6753a00af0bdb5a6a1b9b000c1dc8aaa5dc24d100c1ed506337348d200c1f85461a3bc8cf00bf08d21fa5e6be900bf39dbcdc89a61400bf55ccb8354595d3eb5d5f77a2f8413600b9195706eaebf0d00b97ababf01a702800cd47caf3881450700c5a00e97ed5684f00cbac1d607da998e00c504afada8440bd00c9dd40048d628d000c1ffd59fd3aa0e500c7a62a1ca8ca18a00bf6787b4112db1e00c3a75e5ec81ce3900b9b6552a6b8239e00b9e08a95fcd3cf400af20de42a5a4c78⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨840,96836,0xbdf17692eb3421300bf0158b9e7342650000000000000000000bb1bb117f8090e400bb51166c4fbf25a0000000000000000000b326c427dc2fd6800b55207f0f5756de00c720ddf8ebba91700c1bc582472306f600c572f91c486b0e200c1117b47a7889a600c3973a714c4f34700bf075b3b3edc04a00c169e14890d39f900bb74c4905fcb85600bd92908c09af8b600b5f2f2699693f3200b3c2818c33eb8f200ab3c0443f3362b40000000000000000000bf0218315c5958900bf0acdc14bfd05b0000000000000000000bb2b9923a63f4f700bb618a798bd10d60000000000000000000b386f40ee2353a500b5732b98e1feb2f00c9657cb39d39d3500c1c981ad859b7e300c7cb18e9505efc700c11a1578b512aaf00c5f7f703563fc5000bf10e0b1f5f71a300c3bfd81c9dbae4f00bb8591755fb692d00bff231824dbc8e700b70b0b3aec02c0100b716c2f929007a100ab855799d212b4c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨958,97434,0xbb0f4b3d6a9143f000000000000000000000000000000000000b7552ba989d865e000000000000000000000000000000000000afcfc579ddcbafe00c332eefb9de2ab400bdd6e6ca8569fdd00c18868787d818cd00bd20d812ce472aa00bfaeb144cda504800bb16a2881e3a54000bd82c76734e687c00b789f0372175dba00b9bdf74607e672200b1dac5b670efa1c00aff7b81b676f7a700a72dcfd69ec38bc000000000000000000000000000000000000bb2032a0f4d74fd000000000000000000000000000000000000b7734647cbbc115000000000000000000000000000000000000b13538541a771ef00c57bd860c35413a00bdede79c733388b00c3e59fc99cd1e3200bd30117abe5a7b100c30a80607adf63c00bb27b944236565700bfdea86569278af00b7a93e8256bec0c00bd13f3c9ad5370100b310266b89d6d8e00b337b043b4f8d2d00a7913fe932297b0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1164,97571,0xc1917749f397fc600bb0ae9a813fade700c100375b04765e300b948f01ac8f1cc100bf1828b11de5b5800b73f5891cd93c5100bbf000c62699a4600b3bac535872bf3800b90f55a15d4cf9d00adde27a0620c4c900af28330003e445a00a36303b98690cb2⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨674,118978,0xb5368542a799b0800b5431e408b5982400b54b64559fcaad300b11b728d19030cc00b150e00f54f7a6800b16f515158fa9833ea798d19987f67b300ab0a28b990cdf5100ab6ad7cf1dd8c6800bf77c7abb75376700b9b429344bdb65e00bd89236e215dd0e00b7b413ea2f2878700bb5c692f69a707b00b551075eaa2be0e00b7f0d5fa4930f8800b182a2a3c71bd7700b3ab49abc3dd9c800aba603adb64a41600a9af7b7bda6d9d2009fab1c30e31a768⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨288,115958,0xb13d2973121c54500b1492606041aaec0000000000000000000ad37bf2d6a2577200ad721c7a66d297d0000000000000000000a516eb61c6d881600a742286e1d54b3a00bb6216f6fa3fc8f00b5990f6a11e41c800b97c180f897fc0f00b3a463e83798da000b75c5d5025ef9b400b15186a1ed951f100b5060190506448c00ad991af3fcc314f00affb537cc8451c800a7e16ae262117be00a5d2e2da366220d009bda7a3ea483f91⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨311,114080,0xad55b6a503c53ee000000000000000000000000000000000000a974a2f61800416000000000000000000000000000000000000a1a50cda4c0e95400b75f49eff2f297e00b195e8af19e90de00b57fef70770125900afa9b77c7097efc00b36899ef480df7a00ad5f78ceaee9e6a00b11729e01334ba500a9ae6619c0ee42d00ad1765bafd0ffc900a3baf2d94568b0700a1fdc7fa3c4e8a60097b677ee0bafeb9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨334,113190,0xb36bf62b1ef530b00ada2dc4232863af00b19094fb40e859f00abba5036e5b0f4000af79d176e0f896100a96d3eb82dea57800ad20d3bf25cf94400a5a6eef4808b4fa00a90f20b62907e11009f3b812e8adf90e009de0fe113ce297400934454a94e964e5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,113868,0xa553d528fe15bc000a560c1da4f34bb100a5693ee84f8247600a1351abf144604200a170e8eeab17c2700a192fc77a41b14d3e97867d3dff7daa4009b0d99046681ff9009b6f43b0798fcb900af7f52dc8ad97ec00a9b49103f3e9f3e00ada1c694768678700a7c703376c353f900ab81d8273d04c6100a56f0765235f9c700a91a1fecbe22d9000a1a89c1c20fcd6100a3d6202b9ef4d60009bab0988661361b0099ab274482af56b008fb51bf901b44ec⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨234,114786,0xa15f287f3b13f9100a16bf28771b15fe00000000000000000009d4e9d89ce34837009d8f4a886343e2700000000000000000009523d2b15a662d300974d90f1e7d830d00ab8c05e912457c500a5be6f87146fb3700a9acb2d1e8f1e9a00a3ce8ae4373285500a78b43813d962d200a174e0846022f1f00a526eccf53c1f2e009dba861ab456c0600a113152c338b4260097ee9533f55102a009701687845d3637008bfe37aa31fb912⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨259,114919,0x9d78ff9c1cae008000000000000000000000000000000000000998e41251f6275f00000000000000000000000000000000000091c3acdd99d2a7600a7993ab8d4eec1900a1ca84796ad1eb000a5bb59607ba8426009fdc44e36ed820300a39b7586a013ed5009d839c81389885400a1382fb0820daeb0099cdb61990b40f1009d2f30b722076660093d111d4da62d9b00931e6b5dfe68d640087e1de75dafb3b4⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114928,0xa3ac3cce3b8e8b4009ddcd599401708000a1cfd133110d9af009bef2b565008702009fada6e1436814b00999107091d4615c009d41b49b2e102f40095c5ab8a6438df20099288ca00d09c86008f55a12eed488c6008f06f91ecc05ac800835f0fc971f8005⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115595,0x956eead8b3a498d00957c80c92d6502500958591c9a89cd8b00914a3c30b2980660091881c424c457b50091ab16fa285131a00872f3c3cb87afdb008b10a45e52d3200008b73424ac0d83a6009fb75c57c1a994a0099e740ec6b1d39d009dd6ca0bc5b82bc0097f2ed8fe84b267009bab481c801e36000958b92d3ef34da90099329a1322dd8310091c112950aa73a90093f62aa5c1af551008bb1ce672a4df290087fd4da3045b5f000798720fccbb56b6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116249,0x9167a207111176d0091751955ffcc3f900000000000000000008d484dab8013df8008d8ba704804a2ea000000000000000000081d5ade7c0bf634008711775660c7f26009bad1c17867c8810095da1db68baec6c0099c97b9dff87dfa0093e3651f1af789400979eaee150cc73d00917e61053deae6e00952e96308603c15008db7f54f12407c100910dac5f91aea780087b5735696d9487007f42272be0fe30c007121bd67fd5d555⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116317,0x8d68d6f94989fb2000000000000000000000000000000000000895fef7f8abb6f60000000000000000000000000000000000007dcf735699708960097a060e034ab27b0091cbeabe5b758c60095bbfb84d825db7008fd55132815c341009393438d40054fc008d739460fa5aa15009127521920c35a90089a0cada8dcd75f008d078aa8c5dc3f800833e262d6e17ee900752a951016f698800000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116617,0x9392b7844232bf1008dbc55488e294370091ab6f5b0077a0d008bc27f23ffc6808008f7f5d5460c3f5100895cc7b8a9beef0008d0e30f51d4db1b00855debec36c0ee50087a62b75f49c594007b0d4e93f616e560000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118381,0x850a26550e461c700851a46997c88faa0085236809b3ad7be007f4d0bdfdd24c51007fc444f9eb5a01e007ffef7163f87cfe00714cc453e7ae501007596ec872c88ee900771688b4f4b3414008f7bb2d1d09664d0089a0384324fc15d008d8a4549053ebec00879a1d8b9b43c73008b514f9d3475be7008529a0b891300540087ad6b5d6d470a400811205ee0bd3aec0081d240a355e05a7007742ea86eb5e6410000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121058,0x7fb7736b7b18158007fd195ed6ca4cc8000000000000000000079e63e7748da5be007b5f08e726658e000000000000000000006bf54eeb8f38a3f0071a39b74d8782e2008b508189be5ae4a00856d472a87b740b008954b21c54c3ac700835d98c1bb75627008719959bd483316007fe2e1bc36cf44500835b2832a8ad9dc007ba171b3dcec9ae007d92b580f25846c00734cfb23dbf28c10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123368,0x7b690480f5fd65000000000000000000000000000000000000075a81d638fd7c5d0000000000000000000000000000000000006902777aec2c96300871acd8bddfd7f70081306c1d0585ae30085188bd6b8ca5f9007f1cc695ca3e9570081c3c97151e89f4007b7b37a6eee8007007f0fdb60414b18400772f11d8f9a100c00794eac72acde52e006df5a17e7c2906b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125364,0x81c78aaf5ec3fed007be6dbfe5decb4d007fbbc0435159d810079bde2151baebab007d5bb3668a8a20900771cbf00ed740e3007990cf56d542bba00717cb7d945e764f0073e28dc8b238af2006534fdb418ad77b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 223469510834214709981417006374775431011075299551576802516056278

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
