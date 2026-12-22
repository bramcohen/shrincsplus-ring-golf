import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,62,28⟩
def factors := Factors.ofNum 4275 5201 4442

private def p28 : Recipe := ⟨0,65537,0xcf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨42,65538,0xd71508cf540fced00d715c1c65b1a62500d7163b412808cfc00d753ac7f9bbcb7400d75972c675a7f4a00d75cbd13c10b50f00d72cd2f69941ffa00d75b67eea68ed0000d774b038fbf83a600d950ede6804497e00d546918b372270c00d9bbce93f997f4600d5adbfb23242cca00db21db61c8e6be300d7168e048f968ed00db75040ac08586700d75ed3925f4b0c900dbcbb297130e76900d784295173411d100dbb7016fc4f1aaf00d1936d210fe572f00d711f42942f868200d712ad204a02fb800d713269b16f169000d74fa31058768d100d75569573261ca600d758b3a47dc526b00d727a31f244664800d7563817319334f00d76f806186fc9f400d5d30764a5ee47400d54318661564cbf00d733a728bf94a3e00d5a91abb540a5e100d791ded541c060400d713795e7e7f28100d9026477525fabe00d75aca231c04e2500d93c5fedfb2c42e00d77ef979fe4581f00d919d3e204c317800d15fd508ae23678⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨67,65538,0xd750207140a7e4000d751cc17aff228a0000000000000000000d71cdc5b434848500d724a1b91411cc10000000000000000000d38eeb8939df0bb00d50bad760c1be5b00db5fb5a8444911e00d741ba277845f8400db77b5aad0c5e3900d7552230ee46a9c00db80669b15f9cce00d752f038dce547b00db6af2b2fbb791200d7299da5d47417600db12ddc6149264200d53aaf56a70b29400d701921522857ac00cf43d881910b0180000000000000000000d746f217ff091a900d748992f3c0fe690000000000000000000d712915a9deec7c00d71a4201f8c5a2a0000000000000000000d361a55c58943d500d3e87bbfc7c4f3f00d7ed98a269788d800d73a661f5d5690e00d9080b89efa667600d74ce50f3512a1a00d90e9e70d900a4100d749ba353507e6500d9002e325c1ee3100d71f30c9f8c94b200d783849558b40fe00d522c298cf0ec0d00d35bae67bc3864b00cd50d3a30cd1bc6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨51,69994,0xd5c2e7e3281a918000000000000000000000000000000000000d5289dfbd986328000000000000000000000000000000000000d172cfc5587ae7b00db6503ce84f6c9b00d737a180debc99000db46dc7cbeaf48f00d718e03a7bfdc4100db16618706d0cb300d5c5e2ab1f4897600d9a6176eaa1bda200d532a7111c47ee100d7e8df52ec65e2900d1e5613fd329df900d379487fe2a399c00cb2d157a3564dbb000000000000000000000000000000000000d5a60e35fd41991000000000000000000000000000000000000d50c28def21875d000000000000000000000000000000000000d1150bd2184077100d7f9c8e03b37dfb00d729d80b1226d3500d7d07a907385eed00d70a9fdde547fbf00d78cb2ad5b773de00d5a8f5925c27e7700d72de52ee88ec3d00d515e77e315921400d55daf0bebd6f3b00d18272244d9aa8b00d10090092bbc78d00c953109b5c2e70e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨180,77406,0xd745a854690c3ff00d5625d8daa3ea2900d70ef0acb10df1f00d51b0c1ad97a3ea00d59c7b1b5de8a4a00d3857b6e2420b7300d5137927080cedc00d1a8ec340c1a2d000d30de29da5a67c900cdb4233e6c45efb00cd100bf8e3c109d00c55c6a920b9ba1e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨371,82929,0xd11c9d2a3e8d91e00d123814a9d8e36b00d12807eb54a7ee600cdce6cfeb2b40e700cf05419888bc4a800cf165fe0f6bea4500c73cf3d022199fa00c99739fb8431dd900cb0f1e35337ef0d00d78f3d335f3176900d346c866642119100d72ef56f04558ef00d1e25a013ccda2500d59a6768ce90b9400d12b1d48dca265200d3d4c3098e1f32a00cf213cb7e716dd300d16a84265e6bb8b00cb386e74c88a3c900c9c3f15f25c5be600c166851e06d472700d11ac21d8a0054c00d121a63de900f9900d1262cdea01ab1700cdca52ca77e401600cf03347e6b5443f00cf1452c6d9569df00c7312bd42070b9300c99155fd835d6a400cb0c2c363314b7400d51e31f1040402c00d344ef90fb1b56500d3b482f17fc4f8c00d1df95a5e5c551100d328d9ed441e89b00d129423c281528100d1557991a98d87600cf1f2f9dc9aed6c00cf0b09837946a3700cb357c75c82002f00c73a18f4faea0cf00c1599ad9d40a001⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨428,86719,0xcd96cb193bb31b500cda0010089e8fd70000000000000000000cb48a06e00945bb00cb6f344d06408c70000000000000000000c50d1d4aeceda7a00c713d8fef4d4afc00d53cd2a166c4aea00cffdb87f82cea3800d3cbc7005b8f54600cf671a64cb3d00f00d328f55c0aa5a7b00cda664f87028be900d146850fbd982e700cb88c90adc95c2000cdf665b5a95dfe900c7866504782a30d00c7078f7c823e98900bdbbddfd2f02c720000000000000000000cd90c3237fbe4ad00cd99ee0e850a4860000000000000000000cb41babd8a5457100cb6824838e724360000000000000000000c3ef39155ddaad500c7083060785a2fa00d1c7a5c2fe1691500cff7983100aaeeb00d14c541c80a1f0700cf628bcab9daf0200cfaecd4e39e707500cda04a8a6da42f400cddc77894200d5000cb819e8ab12abc000cb712ad9008da1100c77a2e436ab79ae00c37d2120e4b48eb00bd77b02bc9fd7d2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨476,88883,0xcb199e360ca3b40000000000000000000000000000000000000c7cf402926c0630000000000000000000000000000000000000c1d34228a45260d00d1cb0e812d5f03400cd6dc57b00ede2700d1452e33d47be6c00cbf6b12ce2ddfc400cf98e2ce24b828800cb1ea6e3fbaeb4d00cdb3f059d5cb58600c7fbaa6b49cd3f900cb3e9916e680b1100c3a268be0c9f97e00c343a67b9e73f8600b9d7f4557b7b0d2000000000000000000000000000000000000cb122f5d7e7cc4d000000000000000000000000000000000000c7be0f96ee8029c000000000000000000000000000000000000c19f29b9edc3ffa00cf4aa8b1967ce5a00cd665467cfbc65700cdd6eb25a3b7b8400cbeb8d16785867500cd2917eff76ba9b00cb1729b3437c81b00cb3e9dfcbcfe23800c7ea01cc28cb26e00c7d52729e8e520b00c3854fa4c5b392000bfcccd3edd5c36900b97cf578ea683dd⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨441,90565,0xcbc5c4511f7ab2900c9e1eccf682361400cb3ce0cd26559d500c942acf4d32e2c300c984ba9aacce28f00c75fe76c78449d300c78e6a3fb359c6c00c51b407b55f86f200c50b7cce44c4ab000bf4e388f5f4116600bd0afa914f1a6ff00b540e907ca6a906⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92593,0xc384f1b8fdfb93100c391658fb9018d800c399933e253177d00bfe41dfc3d67dc200c11a1cb54cfb4e600c130ef22ac020597ab90db1ccf13947600bb3bf7131b3de7d00bba36cf3ad4a97e00cb8881a4b5892ff00c733774ae881d0f00cb089aaf29878ee00c58f412e9a5fb3a00c934defd9dee55800c39f25a7614d61f00c72476b0b9b053900c13f6a87befd51600c351ad2541ae6b600bbe2be8776e93fc00bb2206bde2807ab00b1dafb988486dce00c38cb5218134d3e00c39928f83c3ace600c3a156a6a86ab8900bff1f3fa5e03d4500c12107b45d494a800c137da21bc5001a7ab935b7c9329d78100bb491f22d3b731800bbb0950365c3e1900cd99159e7a740b400c7389de984b8bf100cd13c7b7af7898800c59609cef5b978b00cb41eaa8b429f6c00c3a6e90fe486a2c00c930d0f4108816100c1465586cf4b4d700c55ff045648499700bbefe6972f6289700bd2e46a6c7a187d00b3005e69f571f04⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94201,0xbfcbc68c7f6680b00bfd9853751a14ba0000000000000000000bd2d0e2824f7fb500bd5b2e144570f3b0000000000000000000b5c3bece4ec0e4f00b7b59ddc230b84900c7da43c33b78a7100c370e30e7a68e5900c73a8c71b7e538600c1d73027b9211a100c56a3b6f31d80c300bfe317d932f1a6400c3597e72b81e39400bd79eabf5703efc00bfb5f408198c4e700b932f499110b40900b78da07e534ca7600af30b515cedb4db0000000000000000000bfdfcedc9afec4400bfedbb7cd88ce6b0000000000000000000bd3fc665064642500bd6e744c72942ea0000000000000000000b711d2677941fcc00b7e4adcd44eb97c00c9ee4bbfea6bafb00c37dec984aed08100c947d580457996c00c1e8ad475e3bdd200c7798811d422fc200bff76d6e6d679fc00c5681619f08500000bd8d8b10350108800c1c87366b1208b600b94bba061558ffe00b99e6bd5a93154400af7f6ff6d02dc16⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨709,94640,0xbd1734079287021000000000000000000000000000000000000b99024e77c414ce000000000000000000000000000000000000b3823628d57072a00c517e4f2e25d3c700bfb28ed8fa0adfe00c372448da9348ac00bf152a4943b26df00c1ab57a5076944800bd1d8e1b6d33b8500bf9c713318e01ad00b9c09332b3cab7a00bd0c74d75658d8600b54dd92287967c000b3ea79788195dc200ab4f695e24b51bb000000000000000000000000000000000000bd2b9422686b057000000000000000000000000000000000000b9b829ee7cc459f000000000000000000000000000000000000b3e6dbbccd1fe6600c723b74e648ccc800bfcbcca5ec6022d00c581e812e4ea12f00bf267265eb2d02500c3bd6448afc966b00bd321fbcff9955100c1addcbb115d11e00b9e9f1f5393a17900bf17cb86aeae79300b58430ce0e13e2c00b5ff30b9e88f00900abc8660c3a1a63f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨805,94638,0xc357ed8d11b912e00bd1681753a93b7b00c1c6eb9b5cd2c6500bb65c6e1e92b1bf00c1060b22a979daf00b97495255dd43ba00bdf4490f3faaf5000b7237bb2f73319000bb3811acd1dc6af00b1996d8b627175200b317923e0b6b7ca00a7e21c6fa815511⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨473,99771,0xb5df0cc5baca70400b5ee0a0cd4028e600b5f7e243ad8bb4600b32a451f949124000b3572b34d8c773c00b370c060ced6af37aab9ecfdc960c98900ada34a1a3c5a75e00af13c8e5db6912200bf3c0eb6376958e00b9aee69bd5ef31200bd8c7d3c7d22ccb00b904a66af14e8d700bbb17675346f73400b5fe9744fb654cd00b9887a698cec4f800b380fc3f688afc000b5d1819ce4dd7a300af3c4354354d0a800ade3a72e2063cd700a5621122138ca06⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨316,100610,0xb32ba2a06cebfff00b334088c8e661d50000000000000000000af8b402f9adcd4400afc11d30bb556900000000000000000000a941b3960c8018e00ab239f202c61f9000bb8afa0fd6b286300b709437cdf1dc5d00b9ec47d64f4cdfc00b53f59962cff72e00b90d3146c5b07f100b339e168aeab06b00b5f10fc0600f13200afe4f0709ebe96800b33d596bb53b19b00ab95c407c98305f00ab3b4f1c13cdd7a00a1b64d69dcf0b13⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨369,100690,0xaf81c0db3aeb684000000000000000000000000000000000000ad112ec1a1961b4000000000000000000000000000000000000a70ef1c9939f7f500b7ef372ac722f0f00b349f28d1ce201d00b734db43029230500b18e1970485383d00b5535dc767a4c2d00af89cf66bf1344900b33ba4dd572b58900ad2e9270e14d30800af93d5de3ea1ef900a7c0cfdd1c2119c00a7817970e6fd8fc009de87ab11fcd84c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨446,100971,0xb53afa2b185776100af9f887877fe29400b387614c4273edc00adf310ebbea694100b1aab0319e9fde300abe7d703d98385100af846698955308700a96505b14730c1400abd41e41f35af6e00a3bd01d6e88d8e100a3b51d24edadcaa0099e81860b842b43⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,102186,0xa9132196778b8b700a91bc337a33385200a9216e7057965bf00a54898c86e2ce7700a57b14fc112e78600a597d904b8f6c857a9da449fced5d496009fb53aa39a3d70f00a11f7df9c04db4a00b191647c2ea353f00ad04aa5b0de322300afeb63fd078f63d00ab33a93a538cbfc00af05bf27dab240900a9254b2575a937a00abcb72f62c07ef900a5aa19f861b3f8000a9038762f6d565600a149a54ecef52d500a1029fa674d19ff009769de85d68aa06⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨279,103161,0xa554841e1420bea00a55e2bd6832ba3f0000000000000000000a1afefd5aa3786b00a1ebf5407f7fa8000000000000000000009b5ce441cc764a1009d358c8079805fb00adf109fe3e5e55b00a93f2df9d1c506d00ad2de3091bb00c900a7763bc94d1b5e800ab41008a29b949100a564e4cf5be5be600a91ef3bafff14c600a309f29fccb4bd600a5605585df5ddce009dac78fb0cec0df009d6058cb51ecbdf0093d5e15bd020cf1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨341,103286,0xa1b3072dd350e240000000000000000000000000000000000009f2abdc40f9d45900000000000000000000000000000000000099294a9113e0cb300ab3474022696ea200a5894b01e3469d100a976ed10a6e24bc00a3ce242a90261b400a790cfe605eb2ea00a1bc3a70445862200a56a3760b8d4e56009f4b463bf31eaa800a1c27f0eb23fa930099e29c05b0061a40099b44e09a149d7a00910bd94cc7f3714⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103451,0xa784a026761907200a1eb22ba083e0c900a5d752d1afe6c2300a11fcf0bc52705300a3f56358334e142009f1273c0df851d000a1bdc1782ecc236009b88da4e26dec2d009f07d226e07041c0095eba5bf47637d80095f5c1b6547e839008bfa7ef24fb26f2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104140,0x9b3964a3aae492e009b42b0d85fdcb68009b48e54663d2bef0097799d613ea1ba30097af31fce39a50c0097cd7c45116f358008fd91a7d0bd63da009303e8dbd4c072b00934adede44205e400a3e4dd89b6494af009f318feaa99e08000a32358027926c99009d620df50127a3700a1314d2a385f151009b4d012ed1e0954009f086b3e0f9f5890097e08575809992d009b2ae0cc8c6c984009377e09386632b70093135b00a5a1195008978d69a5f73036⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104396,0x9776bfb8c779b180097815b86814e850000000000000000000093d659e8e20d9e300950bd4a41f9202b00000000000000000008d24914f62da0a2008f3f0285a930e8900a11e20c2599e648009b67aedb4c1d9a8009f56ff0023a97920099a03a7abe98dbc009d685a3731362e0009788a1811144b47009b3e72e1b8ae4fe00952135ca11c7bd500978154d1685b9f1008fc08c196971730008def93f63d6c44600816c4f9b499e86d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104215,0x93b7e6b513eaf73000000000000000000000000000000000000911fca1e53e6e6d000000000000000000000000000000000000894303a3fd26089009d46e5adcba0f7a00979abffb72ec6f6009b88ab807eba62c0095dca6bf3e1b2c700999d9cde4ca6b1e0093c1b74f8a0fb2000976d72497ea52d8009142e0e1695eea80093ace4588c21450008b84bcb9821f1000087053959f464cf40079ef953b05b6666⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104585,0x9973b54a660fe4e0093d254cf1af04bc0097bb5914dd47dcd00930bfac9593a4450095cab43b9817c6d008feb71966821831009382b3441d7653a008d3e2dd5f151163008f89a2c0d7aff5e00857bb5809082b36007dcc17b3115f1de00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106532,0x8bb7e6b79d2f948008bce9f97e181319008bdb7d209b4bbfd008774c75aa8ed3110087e12fc9871aa0300890b476a4961ce3007bd52f2d4b9449700811edef6988f848008188b7fb9ee6735009597b938a412a2f008ffb9190d67146b0093da00fd97183b4008f1a77e21db48d20091d2978e71f2aab008be44146517d8a1008f6553da60b8a7700891c233dcc8d23e008b1ae06636716660081c74b912fad5df0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109221,0x87a30074ea874790087b71b97d4aedbd00000000000000000008359ce5f97567030083c1c748ab41dc00000000000000000000776168d4a5e03cf007d27cff6f02192400919f744f0953a16008bffbd53e5f597c008fd5e2db9999da4008b14289166dc521008dbee100c7f8e6c0087c4727a542f561008b4de687b627884008500ede3bccd9f400871f6e8d12bb1c2007dd57c75a1af7bd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111118,0x8390ab9c1f4f6ae0000000000000000000000000000000000007f6acfb7a3bfa68000000000000000000000000000000000000736c6cc1a9ce1c2008d909e0350b16c10087e9d203680a9cc008bbd57907523c2a00870392490006dac00899feff1ecc18000083a01c69198e5b1008733d86c2a70a42007fc864cf2e32f890083129df9920a18d007961a30b0c824830000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112390,0x89758540420b3810083c670d9e79741f00879a0003c0cef980081dace24b7232f2008577cd65064ba87007f7223f9d0cd1ba00830c68edc116a3f007b692c8adf45383007db3fe01dd851e9006fb3a9593fad9bb0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3591395601063834514163175591211341486549788356662672857620210495

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
