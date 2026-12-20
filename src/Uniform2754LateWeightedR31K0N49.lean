import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,49,31⟩
def factors := Factors.ofNum 4932 8418 5500

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d508616595281ac00d508616595281ac00d508616595281ac00d708616595281ac00d708616595281ac00d708616595281ac00d908616595281ac00d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨282,65538,0xd5ca2ef7b3409a100d5caed5b27acb3a0000000000000000000d7280821050957a00d72a9c2d0a0010c0000000000000000000d746b14acb64bc800d75a8120482aff900d90af3f5142d0cd00d503747c53633c600d9645077c17718400d55a719cf5377f400d9daf9ecfbf437800d5cb6f1104e2d6c00db3b88dbf1754ff00d72c3f049f9de4e00db9a8c7f594fb4300d766a12174448fc00dbaf4d59de1a8bf00d1726fcf28ce35d0000000000000000000d7d12bb1e3a52b600d7d1ef55f6778070000000000000000000d92c5915741d4a800d92eff570df71220000000000000000000d94a763be34a91c00d95ed1fd33d20d000d72b481e851f81b00d707923bd719e8100d78f6e33158b89300d75fda92aba2d0100d90a1c0f48ea91000d7d2749fe817f1f00d961148f22782f500d930adbcb62590f00d9c84c7c0e8fe1300d96b47a0683311a00d9bf708ab1d7ae700d3438f991fbd467⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨366,65538,0xd726796a92d7682000000000000000000000000000000000000d7048ba71e3409e000000000000000000000000000000000000d3dc2b92acc297400db2691162dfd0a800d70eb5f1420090500db3f944072d98c800d723b8c8c0ee99300db4cb96238afc8800d72769dda60907600db3ffed29f655b400d708c5f85a47e9800d9eb718a2fd3be100d5180dd0a9a47eb00d5a5f166d8d67ab00cdb7ab617fb8d56000000000000000000000000000000000000d92aee8d1662a75000000000000000000000000000000000000d90831fd2166510000000000000000000000000000000000000d5de4da23c2075300d94e3d4d6a0dc5a00d913034dd7ff9f300d96b2121ef4313c00d9284990203442900d97aaef8e1589c800d92be5a2564bd5100d96d2207e34e40a00d90c8a2a3b327cf00d917facf7975dd500d71a4740250f78400d3c87f42111c76500cfaf3f58e37efb3⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨387,69295,0xd959b0841b06a9600d90d2620016f2bb00d93f38a8806c72800d7e7b2c0f22862600d911921ec403d4000d78aa70b9d2a4f400d79f2c507a6149700d707c5b6193850d00d5d4712e4336e8c00d381ace8d226c4200d1036a02d5127e200cb40f934da9978a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨343,76793,0xd56592400b72a7c00d56c8dcb9e5b57e00d57123cdcfbf4d500d35976f0b51e88300d37ec37ed7d24f600d3940421c915d8f00cbf6f98b3ce93d600cf59b683abee00c00cfd119fc50a642700db89466579c048d00d74b728ea641f2e00db4406f4ae788f000d70b14a22b9efa900d9e55d80a258f7b00d57443a5eb7c03500d939bf207f655a400d3a1809096ce33700d7210c2ce84f5ea00d10d158acd2c2b700cf7af5f5a7dfbc000c7133a539948ddf00d565ba4e3f906ac00d56cb5d9d2791ae00d5714bdc03dd10500d359a9fe354cd7c00d37ef68c58009ee00d394372f494428700cbf86827e99a01200cf5a122ad71a31b00cfd175a37bd273600d9c5ded4df9ff9300d74b931145fee8800d9777edfab2bfbd00d70b2f5e1b928f100d91a2f7de177b6e00d5746bb41f99c6500d76ecb54e137b4600d3a1b39e16fc82f00d553ee3a8a6a8ce00d10d435e62c243f00cda3f31b283577300c714202ef616d82⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨497,82070,0xd32124d1796ea9800d3269c30ac7cea80000000000000000000d1048ecd17defba00d11ed8b3009dde70000000000000000000c9985e555c3f11000cbc1a2ac06c6d8500d97b196c928b4f800d537a0e7275464f00d923a4930ee8bfe00d3d377369de0c7f00d794550bfd6ef0200d32a648a88f891500d5e20bdd8ce3a5f00d1303638c2cefcd00d3963d8160b13e700cd44c11ed0fb3c700cb8b9f6c8f7b96700c351e0b7ed76f210000000000000000000d3214415020c15a00d326bbeac572cd50000000000000000000d10478de25a55f100d11ec4cff345f320000000000000000000c9940a43ce0511700cbbf94de4dac59a00d7b78891b47882c00d537da38e2ea4f800d753adaccd3bd2b00d3d3c34c9783c3b00d5d873dfb99c7ba00d32a849568c7fd100d51b18ef2961c2000d13023a2273a9d700d1dfb7d56bb5f2b00cd43c2db76b004200c9d1ad7b9580c2100c32f47996489a27⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨538,85575,0xcfaa35824ec0415000000000000000000000000000000000000cd726655f628cb4000000000000000000000000000000000000c75d85ff0b33ea200d737e04deeed3fd00d1f8849be6736ac00d5cb368da80f02100d1691e81b80379e00d52dc4c9adbd2d800cfb0ef9689d311800d3509a219e1fa5d00cd928772ba38c2500cfff1b76d3abe1400c94c79b4ff0fe8a00c7e01a2983696ac00bf54650146d597d000000000000000000000000000000000000cfa9e19f0eeb0b9000000000000000000000000000000000000cd71255c121b2bd000000000000000000000000000000000000c7533dc71eb712d00d56aa65e92f655c00d1f8cb0fd383ea100d50c4fdadeda50c00d1692b8eea83f1100d361ddc57a8e0cb00cfb09c607b77d7900d18d098372cf3bb00cd9146d3508ba8d00cf2f8786f02857800c947314db7cc45400c718680ed436e6200bf2e82d310adf6f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨542,88442,0xd30c50c00c37c3000cf6f5e5a007b39900d17f13d5185084900cdf8a8dd25b86ea00cfe117e0a6f9aab00cd1bb887d859ecd00cdf6da46506264900c9d65733ac60df800cb5223f353f3e6400c5109ad2bda7a1d00c32f7b7ed73fb0000bb08c4210c9f323⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨423,91359,0xc93cef71e88ebf000c946f99fb73809d00c94d91a4d6a97fa00c58abc7cd8a631b00c5cd3ed07533c5400c5f3242ed2bc28860bdac1afc45d7a2000bffac97878eb80c00c151c7bd975fe6500d134ffabdd7e46500cbe6e8c9a332a4e00cfa638fb82ab05200cb40893403c9bf200cdf3b670869396300c9520fae3dac4de00cbde17eb499047700c70598296a19eb400c912d2456f41db300c1856cf5a9e84d300bfc9b2686d23cdd00b76ab0b2556cec400c93fb7a38f5175100c949c1d15dfabfd00c95059d67d6c35a00c58fc3eb2d4f30300c5d2463ec9dcc3d00c5f82b9d276527060bdc810d18f157f100c10222231ca90db00c1568524779333b00d10c4d72149356100cbea773235e235400cf70ee220e1b08200cb42ec2df5555eb00cdb6f021f68fee200c954d7dfe46f03f00cba864d36da5d8c00c7081be0946e6a800c7f40a1450805ea00c18a2a5c8a1b9a900bf9bcc3d002e3a500b7780f44460bec3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨496,93625,0xc574422e4d3b46700c57f6aed2fc8aac0000000000000000000c1e29f2d2f5a7b500c31751389d5061d0000000000000000000bb56a5141d9163200bd55d6e773367f700cd7bc495b97de7700c92837924e6f70d00cbfa89911d0981200c77c637cd664d3e00cb24e525996c3cd00c58730407d1e45c00c917669e5c0b81100c330a74aeabf3eb00c55eca91ccd9e8600bde4d168b4117a800bd2a84ad4d1d3e300b3c7e78e7c1a9ca0000000000000000000c584475dffd592800c58f80950f1cc240000000000000000000c1ff2e945cb74e700c325cc8796ffae50000000000000000060bba15091d353be800bd7565dfe1575bd00d122107e7bd572300c932fdcd8870aa200cf82e3e29e35aa800c78a953f8a633e100cdbf6c4abfade7d00c5975120d00dea300cbaacf32487b53000c33f43595d55f6d00c90beea8ac7ecfc00bf02a28eeb548cb00bfc8034cfb9c7bd00b50161b144abf7e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1083,94513,0xc1be54d057526ce000000000000000000000000000000000000bf3b511d09ed8f6000000000000000000000000000000000000b91eb2fff9a4a5800c9c0a0416b9aa6d00c55c8cf65caa65700c928ea3930647e100c3bca88c9268d4a00c7563173e9ecc8100c1c8a10c1276eaf00c54883474078fd200bf62e1379827d9e00c1a5b17266c562200b9ff62ac1ac6bf300b96438a037ffb9300afd54091a5efd10000000000000000000000000000000000000c1e3f8fe005679a000000000000000000000000000000000000bf5f8787066adc0000000000000000000000000000000000000b97cc39396dd61f00cd56a866f7b7f7400c574aad608907c300cbc5904bfc7c82e00c3dd22b44affccb00cb055d7590c3a2100c1ee8c61a9f4feb00c7f5d50a07ecd2300bf87f6a8f3a853d00c5421630690ef2a00bb2efc4047ad6af00bd1014601fc589e00b15062279aa62a4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1180,94790,0xc99063320f2aa7000c1c39ce31ccb5c000c90826d6fe6496d00c12160c40282d2800c72ec97cf9a643900bf2bef768b0293100c51e4a75754337700bbd0f959369772600c15da938da2131700b7437ce666734ce00b91b7f689d15dd400ad66aaa65b43b0a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨643,108948,0xbd095f8256eff1700bd12a334d39a96700bd18b8de870e28300b9270527f03e67b00b956af38fcf77f600b971d7cb2f3160260b16360b4027ee4600b36f9a367bea59d00b3e82dbdc08de8f00c5ce3d31b92086300c123ede80b8832600c5097f5c0f47c1400bf429c027097e0800c307ca3151ec04000bd1cde183428dda00bfb0e114af337e000b98313a55f6fa2700bbcbd8740067ccb00b518fc76768c96000b38fa4f8e63278d00a9f659932698650⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨274,107230,0xb9348d96cd0869c00b93e395e5db5c310000000000000000000b5703b8ddcd9c0c00b5a7ae2336903000000000000000000000af01b2ddb02007b00afe393569c1612500c1fc6b546a4703d00bd3e51b86ab852e00c128cb5b8e2d27e00bb661f47299c3f800bf2dd5bfc37316500b944f7d200ab5bd00bd01dc1017548cc00b5cc9cb318a851f00b92c0ae9e5e3d3c00b158752853ce30d00afe01839cd2e23700a71cb013161bcca⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨309,106063,0xb5759098f7cfc6c000000000000000000000000000000000000b1e404aac97e185000000000000000000000000000000000000ab962337c9b30a300bf22067858ef8de00b96a733b8d4879700bd56c9663a18ab500b79d7a4a023fba000bb627087ca5509100b57e448e119269800b934342e66d235500b30f47acb0155f800b56a1379ebbc43500ad62c8a9008399f00ad1396ee0d4df1500a328be6bf68f1c8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨409,105702,0xbb55aa24b9e156000b5a86ea502da97100b994a85f826ac6900b3e4d2bd342647b00b7a1754d8dad47700b1bd247ad8ed18e00b564366d651a00d00af2bbfeabbe12a300b1883ab45096c2300a93e0051868167e00a916f52d642ab19009f0b1fa889c522d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨303,106704,0xadd446890a8c23300ade40701836eed400adee5f6ad18d47100a9fb463d12a14c900ab28060e07f7e0400ab402cc513ea8d360a1f6329d4baca3500a523c5a5d644c4900a586362b53815f400b7967cdeff47da200b1f2119742be7c900b5db3f76009394700b117fd7772b350c00b3df5822e6b74a300adf56bc31dd4cd100b18933162ae0fff00ab4f80195ddc71d00ad8fabd4273421600a5c275191d0b4f700a52c94c5c0b18d9009b62830730afc0e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨268,107693,0xab0f3fdd11bd55300ab17ab20390091a0000000000000000000a73685499fe355e00a767213c6c3041100000000000000000009f8ed95cc781dfd00a182b030def160500b3d797b36c46f9200af1db8ae371eeeb00b3118deb3c00a5000ad3f10b35c4ba2f00b11345199a70be000ab1d89421ea62a700adcbe2f7ed43efd00a78787640f3755900a9ff983d840ab1300a31460e2fee34f900a17d1e1279e98d70097b0a70e284bbaa⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨284,107863,0xa744c42537432e4000000000000000000000000000000000000a394ba50068e10f0000000000000000000000000000000000009d4352754bdc5ba00b111de99f74877b00ab498280ab07ce600af3dce0d418885100a970a0b3add657e00ad416c4e224480100a74c625325fd05400ab0f8f076c45d5c00a3c76c8356484b100a7332cebc082563009f1e19b02bd55d8009dc8d560d8e9e870093d74785a5c7634⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨369,108017,0xad41eaf6bf0759f00a78078627c67a2100ab74ccc6fbd7ec300a5ad1076ee5e66000a9772e930045bb900a37f9ab47631e4200a7376d8b70bb165009ff4dada2ab732d00a34cfa50151bac1009b019c9e5afd8570099d93965c9cea15008fb88c49773df7f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨264,109091,0x9f9222da3477d71009f9fb5dbe528055009fa8a024d72ce64009baa01dad8dd4aa009bf0d4cc217d481009d0c97c7d1494816093ad33ce827e8a20095e46b20590d79b009741f46cd01f57b00a97c4ca3fce41a100a3c06057816987100a7b2d023d2afcaa00a1ecc1b3c75de8600a5ac6a81df945d0009faeb30ca27dac600a35710c65118cca009d19658bf027eef009f54e6ae990323c009772c27d8c35158009707c54b81a0a47008d309a47392dde0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨231,109948,0x9bd2a5a6d0b6802009be11ff7507aab200000000000000000009906e2e256cc11300992f95d852991ff0000000000000000000915b96317e9bfb3009347b07bff993e500a5b69ea37075ce200a1001779a2b8d6100a3f2827f791c5ab009f18214b209ba9500a1eb6968dcd8cd0009beb37401fe3018009f927839710bdb500994ab594a397db5009bb8939beb681d50093cf52b37eed7ad00935583439b9bfc700897cb5982f34b40⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨248,109907,0x9918d03bef66265000000000000000000000000000000000000955a248477d310d0000000000000000000000000000000000008f1d5eb08b10b0e00a1fc1c88bf37b17009d2710082af64a300a121727f4894e21009b442170133a753009f1f9f8dc8d5c6000991f5d7090d29f4009bde6adbe6d063a009584bc82f1900eb00990bec5ac8beff1008febc4d038428af008f9f7fa527212af0085a6e23ec4d5b65⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109842,0x9f2ad89ffe510f00099591aa876c4d28009d548882c44bae300977b196b7f3903c009b51b273647ba1900954e6f159f72d4b0099150fa724c7b1b0091b1c08a465322b00952770dc257a916008bc9d8ee952d93c008bb6479b4b609fc008177e0ab694e8bf⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110434,0x9158a51b9514178009163f9827d54a9700916b89179a12a36008d6ab68bb714921008da5df2bb711e16008dc750bd805649e0083fe20b44c9aa08008787533ed1f4362008905bebeb991040009b55ca6031d2f790095892cdce2b64280099817cf3d2d530d0093aa436347dd5da0097772b489bda3c40091708ae54169edc0095290948de71d1a008ddc554538c10c9009123e471caf592900892fa85a235978d0087119ba3454c87e00795644fa08b5f9e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,111042,0x8d7410b23726b74008d8028d9fd4f61a0000000000000000000898ed77c9369d0c0089d2d105e2887d100000000000000000007faa553391eb567008391cd2a1ceb2ef009770252d5dc58980091a5fa7b200730100959d25ea4b5884a008fc786eb6ff5b4e0093914e98a0ef4d9008d8878962b69f48009141cde35e4b7c80089ff6dba6df179c008d4eba2bbce68dd008539223e6ea59e8007f07a708f28f84a00716cf75d4e10189⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,111204,0x8995ef78083652200000000000000000000000000000000000085c57072ea240480000000000000000000000000000000000007ba8e1e5e7b6f4500938949e500fee2e008dc27e10f66ffc60091b8ac47bfbeb01008be596039ba25fd008fab1ac6e0eb20e0089a04ed255ccdd9008d540415f5dbc76008705110f7f8ca15008955849b45f9999007fd49e90e6fb70e00756ffc7b726d6a300000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111872,0x8f9f9ff6b16cdae0089dadf9007d0ea1008dcd7371cbee7430087f9c60bbfa1674008bb62e6832d92640085a3c3fbeee7f8600894b5a2bc2437620081d28f362a47df100851b773f94c954c0077edca6bcfe00e30000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114136,0x8154adda2de690a0081681652ffd9cd8008173137d3934328007bcf12007c54278007d3704490e8bd5c007d5e25a28f8feba006f3112ff3eb20800073750f576db845b0073feb5874c13476008ba6388cfd66b470085de4e228f1186b0089c7f0830dfdeb30083ebe191ec7ee85008799bc6967b71fb00817a90529aba1410085150a1d283a5e9007d76de1d291a716007f4a9876f7117130075280b0f30efaa50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117345,0x7d24bcb6dd0b5d1007d34fedbc2a00090000000000000000000776610ad5bc61490077f789a6b3ab351000000000000000000069cb96f3865ece2006f80b00fe858fb200878cacb29eff0eb0081bc02e4cfc1f8400859f24df649604e007fb88952bca87c1008365970f627f001007d3fc40c136897a007fd06abc091d33f0079288b2ceb18ae9007b29c024ec07338007131453f777d05b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119999,0x77f355c50d965af0000000000000000000000000000000000007348f20d7b6ddd900000000000000000000000000000000000065d9ea1c2db989f00835d1407c1ad36c007d82ebdb16f51ce008164c4ebb955047007b75fb6bb4eff18007f2a8d3b90c8d4a00790555736facd0a007b7a9d5d4f906ef0073c53cb595e75e80077019286db84a11006bcbe2a74789f1a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122053,0x7f24f30924413330079424634ae11e28007d25d8c9765c4d6007730ecc833640f50079def05b0c91900007399f75e210e183007723cbbdfe8afca006f30eea5a3b5d7600717eb93b4caae2500631b46e60f636330000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 260134604246050461842124426615991830554015931952551483150268077

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
