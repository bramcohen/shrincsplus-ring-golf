import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,34,27⟩
def factors := Factors.ofNum 5280 9807 5956

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53401118816ba600d53401118816ba600d53401118816ba600d73401118816ba600d73401118816ba600d73401118816ba600d93401118816ba600d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨523,65538,0xd5c129263fb2d2500d5c1e789b41eebe0000000000000000000d721cdaffa9227600d72461bbff88e080000000000000000000d73d7e36a43865300d7514e0c20fea8400d905c541f38fee300d3fce44ce25912800d95d64dee4a553e00d553bfb40e97a7b00d9d1a804bd43da200d5c2693f91550f100db351ce6c3dec6c00d72604939526b4a00db911be55611bc900d75d6e0d4d1838600db9f160acdf591300cfe57a0f225135a0000000000000000000d90aa2c2ed89dc000d90b14b8fd6dc0b0000000000000000000d957e1ccbf3067a00d95af7f882c1a480000000000000000000d977e291734abb500d98f9a480e8234600d755e5204ad78f500d72e45d54b9e6dc00d7c84cd0c3e5adb00d79381bc60c501200d92feece15230b300d90b625d1542f4500d992f406b2513a300d95ced6288a66e000db03a17854679e100d99e1e3875c56ea00d9f4174b71bc17000d1e8e084f5967c1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨667,65538,0xd7179b6292f042a000000000000000000000000000000000000d5e7e706ea181f2000000000000000000000000000000000000d3970bd9eea299d00db1a1595bbac4c900d70326a47ede6a900db315ae5a32065200d7168c7d2ffbb7800db3c8aa1c864e9a00d7188749243e66300db2d96ec013468d00d5f0331ab99468900d9c1cc0e0e8077100d3e93ff47fac4d300d504832ba2dbc8c00cbc5edd87b892dd000000000000000000000000000000000000d94befbd7798582000000000000000000000000000000000000d9215863fe65d14000000000000000000000000000000000000d5df07006d4683a00d974ec9e9d3657100d933ddbbcabdbeb00d99448569ef4b8300d94ad3bebd34fdc00d9a3d204a11af0800d94d0a25a55bdb500d9911bd1000a75b00d9264fcdaa0bba500d92ace38ec564cd00d720b7e84d8c0c400d347ae5d5653ddb00cf04d2a73f9cd93⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨503,69691,0xd975e56fde60a7900d9230730626d96c00d9569663f43fb5e00d905421bacfbc5700d921bd053de662700d79f96919603bfe00d7acfdfad165b6d00d70ba09b864f4c300d5c7cfd562c23ba00d3581df64a643bb00cf376e14a4b82b800c94fcb905b349a4⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨365,77677,0xd55dc84908b65ed00d56522a81d8e6bb00d569f6f1c4752e500d33ba8f63f0f46700d361811203e3b4600d3771138efa3d8242cb5ea17eb2430d400cf1829a57cbff6800cf82afc1964cde600db95517b8ccee8a00d75432b019932a200db49325c656c41500d70daecf0df21b700d9e23f5f614509600d56d41380c308cb00d92c72e1ab940af00d384c01ce9e77d500d700b77edf4247f00cfc3e14a535390100cdab2a4b2823ca600c53cd5f7e90ba7300d55e96a6834c6d900d565f10598247a700d56ac54f3f0b3d200d33ca7c1848ed0200d3627fdd49633e100d3781004352361d42cb699b33d9f2efc00cf19cef69e6b28300cf845512b7f810000db10b203a5fb75c00d754dd5354ac70900d9bcf1ce77f9b1200d70e3a7550699ef00d947281218aab1900d56e0f9586c69b700d79a3c9bdc6e0b500d385bee82f6706f00d56196c21f5e24400cfc5869b74fec1a00cd19649994b8dc600c540151785c8e22⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨594,83328,0xd306f76b65d52b200d30c69d2e5abe630000000000000000000cfbb3386f5f94c300cfedc0b782eca930000000000000000000c90740cef68affc00cb535d6a8913b9300d96ee83ce69797400d52be05be34f4de00d9153291db48a1800d3b8c4cca5b70b200d776658314a85ac00d3102f95a210c5700d5adc5f27a68de600d1079be4c1b210500d353e361db6386f00cd002ee8b2f624d00c9cfce6dee90dbe00c1618d9140bb9fa0000000000000000000d30835fe90b556c00d30daac8e74dfc30000000000000000000cfbdc42f74a846500cff065cd4ed30550000000000000000000c90d1ea3cd88cc100cb5648774bc05a700d7f01fdd1315e2b00d52d1f05984a55100d778ab20ec1e30e00d3baaa80539243800d5fe91122598c8100d311722bccc60c000d526c185e3c125200d108f4ead18a22800d1d57bbe9c69df900cd01cc2518f02ee00c941dbf5bff8df400c161d91f5d03362⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨633,86953,0xcf6af4e7becd566000000000000000000000000000000000000cd28b35af8bd4ad000000000000000000000000000000000000c5aa50b7b58548d00d71a7376c5231fc00d1c60dcb180035a00d598308fcafa39d00d13e4e069c812ad00d50557daff150d600cf71436e6dbe3ab00d3191978ab8c9f400cd461ef09d8b71d00cf90eceb990553700c7d85b53ea9825b00c70395fb1a9ead500bd4649417e3649d000000000000000000000000000000000000cf6d8b0e1ada299000000000000000000000000000000000000cd2b19ce627a43d000000000000000000000000000000000000c5b2639fa07665600d57f118cb0dcb5c00d1c8fef8eb316e700d51643be30b0cd700d1406e4c9ee01d000d365a60cad4ee2b00cf73df8c5484f8500d1832677fffaa3b00cd489d6d3aa946a00cf1674dbb8cd1f800c7dcedf92d5966600c56bc68763eeef800bd448025bb48792⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨690,89820,0xd309a422bab4e6600cf38d612ab4c8e300d1745c908587fd500cda55b25c7fcb2e00cfc75ceaa0cc07900cbcac1a4935ed0000cdc97795ffef71500c96714cf6fbd20600cb1c6193aeaa67200c350488cee8621400c15d9257c80b45100b7d4463de6bb87e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨570,92818,0xc7dbde259a1bfa900c7ec19f19382bf600c7f6c35a240fdaa00c50ed1f2c8a9f0100c54198b014937ad00c55e87313487cb442bbb07fce94a08d200bf24633da9e249300bf8c7c8fb0b2e4000cff1d65cbc4509f00cb85b88732879c500cf4dc77d05c127300c9f626da28a42d600cd7fea99f48e81b00c7fe06e13b754f400cb5ec7a9d71165500c570e31824c04e400c7698e690997faa00bfcc322acc13e4b00bda7d0ab92dee6200b52eee2eb13852f00c7dff56b32b73f100c7f031372c1e03f00c7fada9fbcab1f200c5125af6cba70ad00c54521b4179095800c56210353784e6042bbd2833060d92cc00bf2a0788958d97d00bf9220da9c5e32900cfe0cd0ef4ac5c700cb886a7279d77ea00cf448646968029900c9f9bbd7c5dab9700cd776afeb32575100c9010f136a0849e00cb5b1fa0be3c3d400c5746c1c27bd68f00c77142e56b715df00bfd1d675b7bf33300bdaab956bf08fb800b536da2dc7cbd0f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨551,95327,0xc502adc6931cdcd00c50b4708e317da00000000000000000000c12de1f2fd63d1600c165774ceb7bc2e0000000000000000000b94b2b48480e7c700bb707b4a3a7beda00cd1e870a217fd0d00c7bba9b23b7cfda00cb75f7cd701ab7600c715cd4c016492b00c9a24a0c7a11cd300c51145897da9b8a00c77ac640144ec0900c18a991f348ff6b00c3ade70ef47c20f00bd0e869cf5511ab00bb08893655349ae00b167835607aa1210000000000000000000c50caaece5f85b300c515504b20235830000000000000000000c13ec861e8c538b00c176a64a0ebf2e50000000000000000042b9a6ba55c424d4a00bb916505a57be0f00cfe6473e798a63d00c7c9a1c0d2eb3f100cf3d56b3382ceba00c71ee450ef5b48400cd62f2cdee65b3100c51b570bae3648f00cb416ad2c83b83b00c19bf626e03ea6c00c76ccd9dd4be85000bd1f839c37c84ac00bdc0f49e6deb1f500b19f0e66b764a5b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1230,96495,0xc11ea0736d64b14000000000000000000000000000000000000bd6effcda0ef3e3000000000000000000000000000000000000b7054c16230b38c00c93acf74645297900c3e4f66d4f06e5300c7968ac4d2ecab500c32cacf304e935b00c5c38f2750bf2fd00c1261e33a29f7c200c39ab84d8bb94d500bda6435532a406b00bfe12db153e99e100b904b7bb65dd43400b71e9c220df46f700ad5cb7d8dabcdee000000000000000000000000000000000000c133f19086755a9000000000000000000000000000000000000bd955fe0808ccdd000000000000000000000000000000000000b76489dec4e47e200cd0b23a2485185a00c500f8e8cc1e3f600cb58fae95cec0cd00c33fcada6b84c6100c97f2e2de0a8fc300c13b9c69c30f36f00c75c867ced9cd2000bdcdb398ffe990f00c398508205b0b1d00b9316516107209f00b9e66b0aeb9eef800adebc1c4ca106e0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1387,96946,0xc920b18b933584d00c11e64d771547f700c77303c2ac1945200bf63ee21012c64f00c5992f8b5ab349000bd5e42dca15af9000c36df59c6254f4600b9f0bd8448aab1b00bf969b2ee488bf000b51dd4ca8436a4300b5d532fe472eb0e00a9cda0c0794687e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨807,117067,0xbb5021f8069fd9d00bb5d68398ab60eb00bb66201a20dd9a900b73faabeda9a9c900b77a06ecc1f527800b79b47a29b34a7942af05d030acb3d6e00b1407545c6ab44700b1b2840721e3af000c57e3c0e9e43f8200bfc2cc1d35ecee500c396e2b1df2231b00bdcb3701b50ea7700c170760d02092da00bb6c10aa44f2a2700bf0e1141933b7e400b7b0617ef43dc4100b9e640c732039e200b1f851e8bb9f5bf00b1155fdea18952c00a715d58b061f72c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨286,114350,0xb76081e4f57b0e400b76d5830ab424e30000000000000000000b368e58deb8a6a200b3a97481ee78fbb0000000000000000000ab5f9b042cc590a00ad86f75be5ab7e100c174b1f3a51b70800bbb3a369c2d977300bf9630c763df7a300b9c73994621bc9a00bd7baeb51eac2e900b77650088162acd00bb24e2ba8cedc7200b3d48f74ac2939a00b726cfdcf790ec900af2208328018e5500ad27d127564c5c400a33198c9a2d06a1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨310,112614,0xb384d6fa865feb3000000000000000000000000000000000000afb70e05e82585a000000000000000000000000000000000000a9096878c9d088200bd7c51e2f30c02100b7bc7225d182fd200bba592e35749dc500b5d96409b0e801900b99330adda62e6000b38f7e2fd9cf31600b73f41981abf50700aff7c3afb0633df00b349af969f7f42a00ab0ea7fd7fb615a00a9441fb3f39b960009f1dbe05915ab55⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨332,111847,0xb9946b08fedcf2f00b3d6810939d8a2f00b7c2e609c105f1000b1f7e03798bb01700b5b040bb33e610d00afa857b8386fc1c00b3511be26dc8d8900abf947755612b6500af453e91e59053600a58f54c9d32749300a53690a6bf343310099bace5c5f9be95⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,112630,0xab9375a3f3ba36500aba279b05267cc000abac565988e075800a77996d7f59042c00a7c109f19314eb200a7e9bff682242d3429dffcc79b50091b00a158abe7a44e7ac00a1d4498cd933dc100b5b3ecb1d2f567600aff5b5a3629e36f00b3e0c6514c15ddf00af08dab773c7a8f00b1c2c70f4faf1fe00abb30e6265dbc1500af500b3b608979500a901cab3899b50900ab2117992539e8800a30ff87968c9c0100a11ca18c5aa6293009728ccff7d11473⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨238,113624,0xa7a8ad9ef7f5bab00a7b7bc8e1e6d8490000000000000000000a3a0d8021eb803400a3eec70d9b3e8c600000000000000000009b82278cf9a4202009daeb482f8c036100b1cbd8d1f3a134000ad05d7983427a5000aff7520a7be79f000ab1292678e22a6e00add6a44aa21848700a7c23f460f41e4800ab658eba6414c3900a5116cce8c340c600a7571a7dc6be949009f3d93682c7ce25009d592885e1bdd3c00935cf18ee99dfe2⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨261,113810,0xa3cfd4da23cd17a0000000000000000000000000000000000009ff741c085e0c43000000000000000000000000000000000000992d1abb0eadc2700ade490b4f2b5b3a00a91227d216df55600ad0943f9abe2a1500a7200daae51756b00a9f301cb9194b6e00a3dc8107e68808000a7810dcb634aba000a122352f034744500a37f27f1c4e8f71009b2ece3babbe5200099846076caf910e008f4e34299f3f011⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113865,0xab024982eb1c96f00a52262b660410a700a91a950539e1c7700a330dde8528671400a7091d2af9a79b0009ff5768aff06e2500a39364b1b9093d5009d22299c2126ab6009f7c6b3585d440b0095ca995a4d3fa43009569abd3ecd29f30089f6b2c6db744b2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114563,0x9bd2649ba36380e009be36194fd4a483009beeb7de5dd51450097adae35597b6420097fcd47c6c089b2009914c995cbfb928008da27635000588e009170d77c7680d920091f53946b4066f100a70d5f194fbb6d300a12d96beb29810e00a5237543defd0b9009f38192ab38203600a30bcdfffc677a1009bf639da8dc82f3009f868adcbbbb37b009922d8f0f35f30c009b4872d75acd53f00932497dc204e7f1008f6b50a26c5152d00812b3cef8d7b9c2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115251,0x97cef6aca59cf1c0097dff8c14169d42000000000000000000093b0d5b58c1402f009503c5046f2bbd900000000000000000008946d3ed98c30b2008d72ce8b80eab5b00a30ad257cec0715009d2995891716f7e00a11f20e04e7e75c009b327e844176365009f0754cb07a2c070097ebb02a7cce600009b8615cc43442ba00952047e87664c77009763caed4e6110f008f27ba0bfb4bf280085e659935687c910077d2a99e540c30b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115358,0x93d5a2b4fe1ae050000000000000000000000000000000000008fd3afec7431a790000000000000000000000000000000000008542c6b98a781ea009f0652b900c2ae100992470432006e40009d1a357b017672f00972d4ac0f9261e3009b0327015806b930093e3546b403f92a009780b87eb3601d5009113d5e88606ca900935db40596ff8880089af7a2fd9b52ec007bdd72075220b8c00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115715,0x9b00be4abcd155c00951dd6beefedc4f009912c1d44fae8b60093246022a71f2440095f1c5157bab309008fca09796ab6e9f009362fa2b65bee36008bd319fedf517e9008f195b167e818a00081771ff1902e4010000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117543,0x8b606b38bf4cd1e008b7598af9e941e7008b81965632c71fb0085beac9b2bbc5b500872ee93af50038200875616383fa46680077cf851434f0a60007d1b6856563263e007d83fa372c3c6a60095e904d9e450e0600910e612a21d3e2b0093ff9789334a87d008f0c8ba137bd1410091b992918ca39b6008b89c1ef368d15f008f1bfc3b304c91100876ed60d55aa053008938a570e4584f5007dc1cc6558a2ede0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120291,0x87246d0d448e2a1008735a99311d18060000000000000000000814847e0e6a96920081d8819ffc1e39b0000000000000000000735d248e2c4b3560079243db41c4912a0091b4cef6a821752008bde2b25aa69086008fbd2d6e9ed14940089ccd9a57c4d37f008d72c4a71dc40b9008741122e37981800089cd31d1cd0d760008318a1f9e0b191500850f6523e6a9c950079cfd16db0039580000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122654,0x81e2a492ebcd5550000000000000000000000000000000000007d202bdff05da7e0000000000000000000000000000000000006f68066fb3efff2008d7153c7205eb5c008790d55c6e2d262008b709b69509da2500857961611cee85900892aec2cb962ff20081fabdd842f84ef00856ae729f62640a007d99fc802adb86b007fc5574daef861200755d5e10a863c310000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124663,0x892b017e98fe5a60083422a59129b329008724fdbba04f2b7008128eaebec66e630083ce6dedd97947c007d7e83a1b5980ea00810cf80da02f77c007903bff1e412158007b4816d36d0c247006bae66dbd6294030000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2821058560109299653064412174184465709687896013947920124349853264

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
