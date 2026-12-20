import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,60,31⟩
def factors := Factors.ofNum 4280 5233 4452

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d348b37b4161ca100d348b37b4161ca100d348b37b4161ca100d548b37b4161ca100d548b37b4161ca100d548b37b4161ca100d748b37b4161ca100d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨55,65538,0xd5cfde9a3a85e6400d5d09cfdaef1ffd0000000000000000000d72c05caf53798d00d72e99d6fa2e51f0000000000000000000d74cde75701a21400d760ae4aece064400d90e390b66c5c7600d50699793dde16200d968adf113a49f300d55ea547bf7798c00d9e0e0dcb1a142400d5d11eb38c2823000db3faadab18060e00d7303cae8fcc26100dba0e865b9edd8400d76cce4c18f9f4600dbbb4b797bb4b0200d1d09d8d14f50db0000000000000000000d723f6653d7ff8700d7247003b576a620000000000000000000d77965b6bc22bfe00d77cb0fb573a35c0000000000000000000d7a1419bf7d05c500d7ba9152a78968500d578a6c858b2a4e00d54ac456a33fa6f00d5f6b0e8698f85500d5b990372eb605400d74ef6c2674207e00d724c2df69eda3500d7bcbd9714404c600d77ec816e4d029900d92016383d567e500d7ca0ef626f0d1000d91e816736c464300d1faaa56add72b6⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨71,65538,0xd73065e14321688000000000000000000000000000000000000d70ffd80469bdca000000000000000000000000000000000000d5076cc5d86141b00db2ea8992babfb500d716335e683ca9a00db48e44512332de00d72c59f76768dd400db577f96833297400d731593234144b400db4c9c8733a550b00d71444cfefff37200db04bee8c37a9fb00d531f9d55f3fdec00d712bf02e62725400cf3baaeb744ac40000000000000000000000000000000000000d77f22362b8970f000000000000000000000000000000000000d755eb631ecaa67000000000000000000000000000000000000d547c499b77e9ad00d7aaf143914f27100d75e6e49f9e74dd00d7d093ba1ec4f3700d77a3f0c175ccd500d7e5f79fc0dcf8e00d7805911c45ebfc00d7d7b3035daf79f00d75b62be552325400d77123ff8944b9a00d57e21715dbd63600d371f3f311b240d00cf7fac1308cc310⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨185,69015,0xd7c0ef8078c625100d75dd6f9f2a1c4400d7a0d6faf1aaff600d73f01ec176bca600d7688dada38a97700d7053d11b4e0b9c00d716589a5e479d900d5661c46eca6f3b00d5472128237567e00d31bd6804a626ef00cfcdc74ce20f76100cb367cd698630e3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨336,76182,0xd3ee994b487f98700d3f7d7cf56b076700d3fdea11e09788500d1f1f6ec4ab78ad00d3124d4257ef90500d320ba7fc004ced00cba11045be1ab7f00cf0a26fd04361a600cf62042e1b5a64e00db06db2e8b48dc200d5bc3d13fb6a68500d9b562ce2842e9600d569f43a3c32ca600d94c7b7582577c800d501067d04aabcf00d7b840923b4bc1800d329e218bb833b900d5a8bac26a6974800cf97ca335eade2400cf581f1eb444b6c00c5cf6122b81e7ad00d3eb9309af7acdb00d3f4d18dbdabab800d3fae3d04792bd800d1ee046ee0298cd00d3105403a2a891400d31ec1410abdcfe00cb921d9797f398000cf066a517aac52600cf5e478291d09ce00d778f3959530d1e00d5b9d4a3abd207d00d73ad70334612ca00d567f5e04d4ab9200d5e022fc1c0e64800d3ff06b87050af000d53f6a21070886a00d327e8da063c3ca00d335771281a34cd00cf940d87d5241a500cbd53c8c1e9967900c5b8615ad8877d3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨478,81279,0xd1a0248f5e3317000d1a79ff7ab54b3d0000000000000000000cf8490fed162b4f00cfa96add5e634de0000000000000000000c94ded5a41549d300cb5f37013301eff00d906cdeb5706cc000d3b1940d1b194e500d798fe4625ae93800d3495c33415ea1300d7200cb4b9c38e500d1acccbcf82a14900d55f082cb1c62dc00cfc1bacf006351500d331d6e668a2e3600cbf4859aab694aa00cb47fa48b8408da00c31c327e79225700000000000000000000d19a588263410b100d1a1caf6e5da0b00000000000000000000cf7d25a707a4e4c00cfa1d7041d1d6440000000000000000000c93338cb88644dc00cb50b60e2771a4d00d57a90f00bb08d200d3ac94b5a86df4000d527db32efb4b9b00d3455d337254a6b00d3a200d77a874b200d1a6f1a2d0e756000d1ffe08c76cdea900cfba0d41a79843e00cfbfff552870de600cbe550505ba5d3e00c7d0a2cfb8be6df00c1db5ceba4ed1c5⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨476,84843,0xcf3c2776605ac67000000000000000000000000000000000000cd1a2c4bf8076c0000000000000000000000000000000000000c71e924e1a91fda00d5c0167a7619f1300d16ba9f586bc27700d54d52f0f78f30a00d10746b5c91bc6e00d3bc1996d3172a900cf40eb1b5564ae900d1f81c2d1da4f4e00cd314912b60beb900cf889f916bf74bf00c906f74db0f07d600c791128c16f707d00bf21a81aa967ecf000000000000000000000000000000000000cf342d57c54540f000000000000000000000000000000000000cd1043c131b330b000000000000000000000000000000000000c5fcc2abfada0ed00d343af60df53bf400d1648a14d335cc700d1e3e1c77779bcf00d101a9f0f1bb1b600d1436fc9f03948a00cf38e384c2560d300cf713b7857c9cd500cd2721ad745203d00cd2167163cbe47000c7e9eccaa4522b100c51de5a4ece67cd00bdd5267850a19e5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨446,87893,0xcfedbd34ddb0d9000cf088deda596e1300cf63758768fc6b900cd6df129719df9800cdc3835a41ae52200cb9f352d373972f00cbdf1ef4af1a03700c95bee297f2761e00c94a41b6171f46100c39714fce89030500c1431ef147f18fa00b97d210f7b43900⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨305,90987,0xc7d5c9e8a90bcee00c7e47b34909c16600c7ee21846d41aeb00c526d880a85719800c5580b93b714a4000c57414141f09ecc76bd3fe96fe67731600bf7d451f9bab61a00bffb48fde8620a000cfc43debb0f3c9900cb64ce4bcf7366000cf36452651e77a400c9d7e2446a3d85d00cd7117d00763b1400c7f4b486379c09000cb63197ae37c7f400c585de07778489b00c79ae1adcd001be00c12434265e2675a00bf567f3c919cf2c00b71582b1a1f0cbb00c7d6f2d957e570600c7e5a4253f75b7e00c7ef4a751c1b50500c527e5585c1c41b00c559186b6ad9cc200c57520ebd2cf14f76bd45f724862978900bf7f410c3bd624300bffd44ea888ccc900cf24a6997f9031b00cb658be3560658600cd94142b1deb18200c9d8e0c511a7b5700cbe33864a85a91c00c7f5dd76e675aa800c9d5d1bc4aedd8c00c586eadf2b49b1f00c71693306984cb500c125321cae3bd6e00bdcb28193ec9e6200b7184c3ea7a9715⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨369,93376,0xc5168afbef7746200c51ec700204d55d0000000000000000000c16c171ed3a411500c1a48c4a298660f0000000000000000000bb17c0723fe928a00bd058bc68e54a8a00cd199aca9f1d5ad00c7b7aa7b1b1600100cb78aaa9f92226e00c71b28f8c6bca6e00c9b5316fece28f100c52482ac801ca1000c7a2de4c6f04c0800c1ca2d582079b3800c508aee8141ff6200bd7092863aede3a00bbed7e17ec9d49900b37f15a4549afd50000000000000000000c51d53d3da6bed400c5259346fbeb8dd0000000000000000000c177f0e0ef29a4300c1b07b99e61f7370000000000000000000bb292dcbb50bcac00bd11f05680435bc00cf40b08e8e82e5e00c7c0fc6ab56889c00cdacf219e07e2c600c7213a51b8ddd1b00cbf1df747dbb61000c52b514a2c9fe3100c9dd0136facd61800c1d62a55273894c00c72d6b6eba2b05d00bd7d26f5f4c11cd00bf18fe4017563f200b37c8273d45b3e5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨818,94317,0xc1513173d5db48f000000000000000000000000000000000000bde0e83b4aeb034000000000000000000000000000000000000b7d4deb431af96200c9504235488a68400c5056739bc05a1600c7be1f17c1a87c100c34e57015b725be00c701f037bae5a2c00c158da47ac2be3600c3f19e7957c6f5f00bf0dfb4eff0402800c1426efa4a6a53300b98e149460d541800b928176a04901a100af87e2509a333e7000000000000000000000000000000000000c1623b405bb5088000000000000000000000000000000000000bf00ca8917efab4000000000000000000000000000000000000b90e8ae00ee313700cb7eede5bdc3de000c51070520a497f100c9fc0a5885c166400c35d1b27e5532bd00c925bd16f70e52100c16a00ce760f2b100c71b57c00f9ee5a00bf1ea6a24ed5e4c00c36f2f71778e65000b9b7fb5098a467c00bb512fe9f3823a200affdfa26ff535ac⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨912,94586,0xc7c41ebffa4f4e700c1494c07cf94ea000c72b0b71a32784a00bfa5df9b2e6e83000c558320b9ab137000bdb4bab92cda40000c347a873a32dc1f00bb51530a3fd180500bf96976f492490300b5cd19ce8d84a7a00b762cfe062296d500ad0b0fc2482394b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨527,100077,0xbb1581814783d4f00bb1e525f52284ac00bb241c9e470206f00b754cdadd1dacbc00b788e28dfb3394c00b7a68f71fbfeb2e76afd184f99aa01d900b1d78659f8de1b600b33656408f0f43e00c3731da2cdaa42300bdf9d24e309901800c1cfce244e7422d00bd309b45032c6d500bff814ca5675cfe00bb280e7665d767200bdc474e3a4dbae400b7b96428ddff26a00bb085f6f3d8a43900b363fa265d518f700b30c37d898f5c1500a984d3128f1ee75⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨315,100974,0xb75701a6c703fd900b760c9735d53c9c0000000000000000000b3beabf74570f3300b3fcbc861b65b250000000000000000000ad6419aab50e63b00af44d71b847c38200bfcad75a95fd70900bb3397ede57c90c00bf1cbddee583eba00b97090427218bda00bd35963f77c6e7400b76799119eb6fb700bb1b997d82ab07e00b51303bb62c65fc00b765ed0e929152900afc56c9d815515900af596de3f57be5c00a5d7a0d22375c67⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨369,101043,0xb3b4cb82dbceaf0000000000000000000000000000000000000b131f107fb406f5000000000000000000000000000000000000ab2833aed7242a100bd1c1828aeff7b000b779e70cbe9bf7000bb60f629a6a025b00b5c5f3ed464b8a500b981c18d386b34600b3be158edb1220200b76453b1df3166e00b153953e708f81f00b3c33fdec83d8fb00abef62c4b62893300ab9dd9fc031471c00a302ad7fed08463⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨451,101298,0xb9650a5790db97000b3d63e874be5a2900b7ba03dc61664f800b3193cbcddf73d300b5df7a6e1f996be00b1112ba7217821500b3b1806cb8ef50d00ad8bcf88092add400b1024aba7ad0ac700a7e170b2efc5a5600a7ccfababdacd18009df79500b33fa11⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨306,102513,0xad2fd942eb644c500ad3983ddee8a1c700ad3fdd1df6a737800a965d475bc545d400a99dcccd733d37500a9bdb0e58dc747476a1b7a497897587f00a3d099b0f9bfc0600a532d11972df53300b5c175e7dea9e8500b1235ace92a0d1d00b512153fc2120a300af566da37497ce100b3226a614cb58bc00ad4430639a09ade00aff9c225e59cdc900a9d1ed89c08822100ad19562bfc212fb00a5606beceb9f4c700a50b87ea2ab87fc009b6cecbc7306aad⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨280,103518,0xa972ee99eb36fa100a97da569f8e8e4f0000000000000000000a5cf2c09342941d00a708990b9e2459400000000000000000009f69556a659192f00a143a3ae965c27b00b312d770fbcc7f000ad604727cf21ca000b14c7de73e43ae000ab9b20bc1b2db7600af5f74be11330b700a9851b845a657dc00ad3782f5333fdf300a71e92522f8fd5000a978d7a1df907ec00a1c381626cc866300a1672530e41e6ed0097d3d182f025e12⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨341,103680,0xa5d382dde800e8a000000000000000000000000000000000000a33c3e454d6e5ac0000000000000000000000000000000000009d2f94382d5e1f500af50ba10effdbe900a9ac6becb47f3f000ad977857149d0c600a7f4e59b48322c500abb0da9c43cb39100a5dd9c7db0f22e000a983b79d453595400a35fb9bfb8b7fd700a5db20a99f5cd39009df2f2eae367e95009db33329a20e4890095075b36e7e7dec⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨407,103871,0xaba2d19644de0fb00a70810299723c3000a9f9913c68ffc0400a533dc4e732182400a90b232c8a04a3300a3231c82759c9e800a5d689b5c753fe3009f9ad97431ee2d400a312074143b170f0099f2bdf831560830099f0f5af265d91200910b44c93d0fe5a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨267,104904,0x9f4543f66e1a588009f4f91175acd5fe009f565514f5a63fc009b7a5faea564713009bb4786d85198bb009bd592b7213047a7693dd2310235722e0095ecda4bfd112e60097439ef54c6d2fe00a9060a8ae85cc9b00a345e7ee998e31d00a7386a6e349728f00a17671e0430485500a543c62229d4e68009f5af11353e998f00a3146afa2222196009bea9431c0c0cd2009f308102e1aad72009772dd59aa3c27100972c583e4ed702c008d91635032bb0d4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨246,105643,0x9b915dbbb197d92009b9cd1556c98c60000000000000000000097f2069156e8ec300991b8eb511e94b200000000000000000009190d6fea0c899200935eee38db3201700a5406fd1d709da1009f8ad3294dd67dd00a37c221943d65a3009dc404e95e0c4ea00a18aa39630a6297009ba4cac74797188009f58a48413fabdc0099328af58ed04b6009b9e1454dd43d320093e47b207f7494200939c2f661418810008b0773fdc9d6a9e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨307,105547,0x99004fd0ec7e88c00000000000000000000000000000000000095594586da5f8600000000000000000000000000000000000008f55fd06b11456b00a18ac52849500b8009be3b6186403653009fd5a70ce9f7a3d009b16283b0a41867009deb7837897d44f009905bf7fe93a19e009bb313771ecb03e00957ebdaf393c23f0099097f19e4f4400009112cb222b9300b008fff813c9e1d28d00872ee2ada910003⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105544,0x9def6e1db041f2e00992d4a148831a41009d2689c55743ca200975a386d6854ed0009b3349f9bf18ccc009543e36ba20dad300990c2e3cae32d810091c7b56b3478731009538734a71b1be6008d1b713441093da008d28139e716f9830083240c928324fc2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106135,0x9162d76e30d090d00916dd06011da22500917522ec8109434008d993eb678ea49e008dd765f5a761ebf008dfa88ea8cbfb3300856372411889def0087f856d16c4572c00894dfd5e525a3c9009b2be9f65ddf0cd00956b59d22938af5009960eb81a83041900939c213e0f95d780097698a093f3a7a6009179fc4f01b0fd00095315abebb20b74008f084ee791368e600914c2628a0028a9008981e23f372ef8800879c0871024bf19007b4aa5996eca9f0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106728,0x8d922afddd561ff008d9e5a1a3160cbf000000000000000000089d7bc700b72cff008b10a66c85c504400000000000000000008136d0c43b851980085074bb708e09de009753a834c4b7e4f00919a0a2bc1773c200958da5da7789e78008fceffe7b29429f0093964d57e5ad3c3008da6b69980ac73000915a995b388e87a008b28c2a94826a73008d890357b0b27400085940d45e6d4ae4007fdfd960e6d738300739c097f0a0a5da⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106971,0x89c8dd13f663efc000000000000000000000000000000000000871366881186d2a0000000000000000000000000000000000007d383cefe7422a500937cdc13f47d1ed008dcb4ed965f337f0091bc8eca4d3571e008d0276db797194f008fc3e0c19c77c210089d3b7c7f589f1a008d7c2d6ce87aca6008739885fd6ea1be0089992dee88244bb008133d29cafb7e3200778d59c36b1e43000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107855,0x8fa42257d400fd80089f8ecb2043bf5e008de48a1c249074a008917cf4eabf0484008be05f7c337f3f10085e770048c58b7900897d5d74b25fe9500832021400967edd008559f1825787ed200796ae09f8f1e4bb0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110337,0x819703952ba65cf0081ad8d0a7be8edc0081ba4fba1852125007d253c1b748cbf6007d8767924c16b53007db7bc43340d5a2006fc062f23c49f740075122798994504c0075774f78d5e346a008bb9deff8bf1150008706fac11f5c6e60089ee2787744409a0085188152fa465c60087cdeacbaa065880081c301949b10ff0008546a6d8e354232007dd644bb8f48d7c007fa09d8904f61750075b31cf2a2fa0700000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113705,0x7d64f23d2f9b2fd007d781fa276960e5000000000000000000077d42640a2c89be007944852e5fcc53b00000000000000000006b51be64f53f01300711ab321b5273f70087aa7343f40b1090081f51672ecb3dce0085cd0d9b90e1f8b00810125a1946e41900839bec434fb8f21007d84d547a108b540081172ae0bfadccd00797c34ce67bd220007b7fb4c22b533e00071c0accd94ce5880000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116408,0x7936ad76ac1bca500000000000000000000000000000000000073b9939bcf110de000000000000000000000000000000000000675c4551e419c8800837faf27b1c7850007dbe3d081e482e4008194b4f3f73f200007bbdce545f44343007f5f23977c5503e007944a54642e38a2007bd1426afb4b07500752aab7da75ffbb007752ac8b77826dd006d51f606c5bd03f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118400,0x7f48d452f93281a00797b964555588f9007d5479b1bd5c1e70077735f6b0a0116d007b1fea752e845fe007504a211cd2f0ba00776f0dcb8e8bccc006f9fac41ab8c2a80071fe7cfcf5249d70063a05987730b5a20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 562067602205324924661731354374927943573042023103425596565432953

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
