import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,57,28⟩
def factors := Factors.ofNum 4288 5284 4467

private def p28 : Recipe := ⟨0,65537,0xcf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨49,65538,0xd7168b76876602700d717476134d25c100d717c2cc4bcdbf600d754834f3f452de00d75a612d673cb0300d75db8ebcfb001d00d72a087a1b5700000d7595bc00c3491c00d7730b54120f72d00d953a0acd64e37900d54923795d75df500d9bf01e13b5aac900d5b0c03db21cf5e00db239385a3ec2c300d71816e1d1b4bae00db766f9d8d9784000d75fd7f2096479e00dbcb9823ad3ed2400d782c3a312043ef00dbb2857a3550c6900d1709069b66cb8d00d713c544ca9796000d714812f7803efc00d714fc9a8eff52f00d750e143ea5ae4d00d756bf22125267200d75a16e07ac5b8d00d7255ff50a721a700d754b33afb4fac400d76e62cf012a8d500d5de4c62da4082700d5460397429db4a00d73ad55b5ab357800d5ac91cd91782c600d79abcee952253b00d71550b014e64e700d9078b82bcb1f3400d75c35e6b47a30f00d9416052f6f829f00d77e1b1e011f59700d91b2aeaf4e233f00d1427273acfc941⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨77,65538,0xd74d22ae755aed000d74ed0d934b88530000000000000000000d71890093449d7700d7205da45d2816c0000000000000000000d378d8e4f6fdf4100d5008f863427cde00db5e62bcb2d335100d74064bbb9762df00db75b0aacde324900d7531f1933ce2d900db7d683ebf5570200d74ff6b482e4c8800db66a0dd6ebac5300d7255f02f66583500db0cd2a53263c2d00d52f9a43837815d00d5cbb44c8f765ab00cf138006e0c46380000000000000000000d744fbb40ae88fe00d746a5c3b4b90530000000000000000000d70f7d151d3bc1e00d717380c4cbe7cc0000000000000000000d35196d5799df8d00d3d86dabedc0a7e00d7f3a07cdb19c0f00d739db73d902af500d90ad8ad3b9975f00d74bc8487b4f76000d910d5daa3255c400d747c8d2ea297cf00d9013911c24aa9700d71c2d96c65672c00d781280174376e000d51ad12cc9ca83800d33af616038cf6a00cd25284e3e81c12⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨56,70122,0xd5b5f33914371d9000000000000000000000000000000000000d51c29504bf3fbd000000000000000000000000000000000000d14e4e4ee17957000db5e7896c58279200d731ad7b6189d7900db3fe2a4a0ee76800d7128eeffcadd4100db0f1755bb2261500d5b8e878c4dd13000d99765784fdd54c00d526195db54481d00d7ce238ae2ad06700d1beb3ed79434d900d33e2e02b5a2c7f00c9dfda06d232b31000000000000000000000000000000000000d59cfb53689116f000000000000000000000000000000000000d503d5089ef23a4000000000000000000000000000000000000d100035d8bd205700d7f884550cd503f00d725988da02c16b00d7cdecc8eb20b8600d70620ff0d6558200d78899b8fdbf90c00d59fdf51af46dba00d7282f70bb914a900d50d834e72112a700d5502469b37408900d16be68121ffd4d00cfb8042f336b4a400c918ff73362a4d9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨189,77629,0xd73f2285b105cc100d5587afbea0130300d7081c2a0c2b2de00d51200c0177717a00d58ebe85e8abf8400d37644e33ef1c5800d5069d194e1968100d1928f76d0820ee00d1f3dacda62bb3f00cd8959f677b45c000cbb8bbf215da9da00c512ecf53500ecf⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨354,83278,0xd10b046e78748d800d111a3a6d72dead00d115fd061b8c7a800cda727341a519d900cde013e2f76462700cf004199ee42efa00c70c7b00548d5a900c965002f743a07600c9dec3f3ea7d1bc00d77dcdeb00b5d4400d338009ecdacb7600d7203b2798cc82c00d1c9cfc9f9d1e5700d58356ada900fd000d118f38e8cefc8e00d3b4973f105824700cf0a8c1836c402c00d14821617c4bcf600cb14a4aabd0814300c96b9b2282a90c500c11f137d34947e800d10973a79612ec300d11012dff4cc49900d1146c3f392ad9300cda3bd66986e06800cddcaa157580cb600cdfd19665aa248400c5ffb3b12d9df3f00c96045d0da8645a00c9da099550c959f00d51625cfe0476e100d3366d221e5a8c600d3a6188ecb7f1ef00d1c775d89ba03c600d31ccd4e3819c8200d11762c7aa8e27a00d1436b0f4b1612f00cf08d73175d237500cdec396d8aef8e800cb12477b702e33400c701a94f9db3aa900c1158dd152ea162⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨412,87186,0xcd744ef6f429a1000cd7d0268dc01fee0000000000000000000cb252afe277ae0d00cb491dda22f46450000000000000000000c3c1a18791e491000c5d940d203de3f300d528bb928cfbefe00cfdc5ee06dd447b00d3abd5b66599f9800cf4d239feefa0eb00d311b014f3cffff00cd830c57e91220c00d128ae807be428400cb60f8b0d080e9300cdbd8416d13a42700c752f7b8e264ebe00c5aaef981e531f900bd5e385c006cf850000000000000000000cd6f5aa89aa842f00cd7804d5eb0c9510000000000000000000cb1f9c5fee70f9300cb436c351b1a2ca0000000000000000000c399b9b7f4affea00c5c719a963510da00d1b1bb48a5a30c400cfd73ed9fa8279000d13a56ff037133800cf495a3205dc42300cf93a599ae4e10400cd7e087489d556b00cdb83fbe9cb0f7c00cb5b30d1c4e0ebe00cb4d2665ce9660700c749720f62bff0d00c340948f0252e0000bd2cb65fa1c91e8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,89405,0xc9f7abf50aae95f000000000000000000000000000000000000c794f225bbbaf6e000000000000000000000000000000000000c17e94a6e4c3fb700d1a436372aa0dbd00cd4e02643937f3400d12797d952aa23800cbc77504599a88700cf700a51246d73700cb007f33fece54a00cd830fa2d9170a200c7bdab6b2b222fd00cb149fa68abe85600c360a2294a2956a00c1ffdac4b4d464d00b96acdbf9198296000000000000000000000000000000000000c9ebc8bc562859b000000000000000000000000000000000000c78775d668686dc000000000000000000000000000000000000c1540201880634900cf33a4069a0259800cd47eed00e97a9c00cdb324fa67b345600cbbe6f137c5ce8f00cd0fdcd09d1ef6b00c9f5038566c495100cb1fa7d169bf33c00c7afcd96930ed4300c79e70ad218b20500c34a7b51fc2dc6300bf7971cc295f5e900b929d7cea8fd555⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨461,91085,0xcb9c8f82438fa6a00c9af8f7cd0923a100cb1e2398fff0e2800c91ed3c95cff48500c95b9d29c24f61800c735236bf33573500c75f5a32c723a4900c3e7e27da9ce06f00c3cc53428f468be00bf0eca25261b80200bba14141dba83ca00b3de2af11ec1367⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,93124,0xc34d67ed15bfd0700c358585bb7a03ee00c35f879a1d8115600bf93a1cd585e6e200bfd89f39941915a00bfffee7671793fb70b7a2c565094304100b9f61f93425bfa200bb4ee2f2d1ddc9500cb58c4a091ea59600c70d6da33590e4500c9cdbc599f3aa1c00c55b332d6a233a800c90ad78154c840000c3646caa9cda69800c5f1bdcad076cae00c10c701dc26912200c3162cd4729144900bb823022325ee2800b9b8f02a609450a00b15c73e69c0792800c3539a02536178b00c35e8a70f541e7000c365b9af5b22bda00bf9e7ec5375649500bfe37c317310f0c00c10565b728388d670b7dfec3c85e564200bb04e87d034565b00bb58bba633f532000cd6861c837860e600c71199de825d27b00cbe2a5994e48b1800c560a9d503f798e00cb16ed33d83731900c36a9ebfda7c11b00c904243d9bebd6100c111de99b1e4ffb00c522c5ec31a188c00bb8c08d594764b200bbcce84acbe408200b17712f54276a60⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94776,0xbf80a4883b5066900bf8c869f655a8b90000000000000000000bbe88c85caccab000bd1b770264911570000000000000000000b555aacdc3e33b200b754a22e5378f9200c79773dbe72be7e00c33c1b98877418c00c70c495978c772700c1906f9decafe2200c531a46b808a45600bf94ce14103819a00c31ede86e37a87a00bd359910849be2000bf613833c152fa800b7e289dc0e59c9600b724d94d8e2398600adb7a67ba3f78b20000000000000000000bf9035a7e51faf500bf9c3c6ca3f1ad50000000000000000000bd027f33a73816a00bd2a1f6cf3063850000000000000000000b5a3c33007fcc4900b776f445288d0a200c9a9e7c324ac0d000c3467327e8714d600c9186fcbde17bad00c19e347796d7c1000c73f7bf5bee488a00bfa49cde5ddaa3900c52bdc6acf57dc300bd448838237dc3400c1713757595c54900b9035b8fcdbce8a00b9321c84e94b84f00af123696cb78738⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨712,95268,0xbbc80230f2725ec000000000000000000000000000000000000b93dc771852d94a000000000000000000000000000000000000b31f37f74755b5600c3d5c0e89811e4600bf6ba612d8e38ed00c3344df8ff0b23500bdcbc715248281100c15fd13d0b3017700bbd2ca000131b4100bf4e26ff4f4101b00b96657c3b18d17f00bba7cf102dae1a600b3ff00e9cd2cc5500b361e67ad66083600a9d64a987651c89000000000000000000000000000000000000bbe6d41cb22eace000000000000000000000000000000000000b95b64617253714000000000000000000000000000000000000b36b09da239a63200c5eb071d20b4f3f00bf7f308438aa12100c5424460fdd80c400bde64c2d7b8653700c36fc01ee6e9cd000bbf1e946ade1ce300c15d49136f3fdb500b984fdf652e41b200bdbb0098d13fb4c00b5266ceb980922400b571ed82f685f2500ab3c44f3512c862⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨818,95289,0xc31a756b078dd4000bbc407fedecf14900c172a33b238fc2b00bb1f944c0a3868800bfa61ea0f78c1bb00b926c9617ec5c9300bd8c7b0c352c70800b5c148ca9768ac300b9e16d4a54085c600b12b7259610f0ff00b1893cee4e025b000a742ba5a7346d0c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨465,100699,0xb57286f32e47d9b00b57e7ec7408493e00b5865b03607719200b1bf06fee8b1dfe00b30253ca32f27c700b31629e4684cf2570ab234b634e60b4900ad2bb54af2a69a800ad8cbfc713418b600bdfb3366db78bb400b95825a0f2f115d00bd3ac99cae417cb00b79b72c929432e700bb5322df40e162400b58bb5ef71803e200b92cef8f33361b100b322c0461dcaf4300b558f83e348e7e500adc82395cb5107d00ad4cf17bb2bad8100a3d0da70e08c081⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨306,101495,0xb1c2b2361573db500b1cfd48a8b7d18f0000000000000000000af2023ac16dfd9e00af494827c3441ba0000000000000000000a7bbd674be2954300a99775174c093ba00bb33739dc5c859100b59b36fd0d84ca800b97b61f5d8b0eae00b3e990493f0369a00b7993d2e1f7fa6400b1d8fa95c9457b000b572e8a03bfa55a00af64aa5073a555b00b1cbfb7fc23c98500ab1eb8d8a37c6b600a9a6071e31f1fa100a119d8286aab6ed⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,101522,0xaf1a98b939f05f4000000000000000000000000000000000000ab855ecfc2defd0000000000000000000000000000000000000a56bf652052241200b77643209c30af500b1f0d68ae2cc0ce00b5ce7ccd45a715500b1289ec0fd7b88a00b3f5b453115040f00af20c17074e03cc00b1caca4af228d3f00abb19131a349a4400af1ddedb3871fb700a733913d004c09b00a5f1b4fbc61f54b009d301d7261d9c50⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,101749,0xb3ceb3104eb43aa00af302d00b899e2100b31cf4151b7c51f00ad69c210c5bc9a400b132e616b15f67d00ab5c2d9095c5a1100af12b3c0cd2a2cc00a7f0f1791b6a04400ab41db3250faf7d00a324da454d06fb900a30fc8a43115b500099229b368da60d8⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,102953,0xa77cf4353bd1ef400a789464b1e1b52b00a7915dce7ab308200a3b93f0462134ec00a3ff845bc044d1100a513c738461f85b709d02b78ace85a3b009f1734b664040bb009f71dc4a67167cf00b11eabe35c4fe7000ab7318ecd9f0d3c00af5be42b2e7fbb100a9b1b1c1506b8f700ad6dfe8164f98d100a796e11d554623f00ab3b71b9eda3cc400a5207b6306b202600a7588cba08fd384009fa957858927af6009f3721c796d1dcd00959f1396d4ffcd3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,103950,0xa3ca312b49ea41300a3d7b3a850c65750000000000000000000a1194f45a92418a00a1426f61f724e2f000000000000000000099a835b86e43656009b8028346c4474200ad5933708560c9100a7b9d1d7499e9fa00ab9f9980f5dfe2b00a70068e10b46cc400a9b44955fcabd0200a3e11cb99ea440f00a77f0284e34508800a15dd1c9390b72e00a3c8063b3fb6ba3009d0d89632acddca009b9ed2d1429616300930876f16be8b13⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,104091,0xa11c851789ed36e0000000000000000000000000000000000009d7b22d2fa3b45a000000000000000000000000000000000000975f4debad2047400a9a028880fc2ae600a5087049b3d404b00a7f545d93e0e98e00a33391066436cbc00a708820320fb1ec00a122d005f7e64c200a3d59dbb6a1757d009da6f91ecc3a87700a11b9eb469bc5aa009924b489d9ebaad0097efc41100e4668008f239d758b47a82⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104263,0xa5fd09c5965b75100a140a17bac7583800a531df1f486a98d009f73ed9565ea4af00a3412880e4718b8009d5cbb73e1e198900a118404bcf3ebb40099e53095984ae8b009d412c4de81392100951c50c782ab3d8009510ff9567774b7008b0610468c4c51f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104986,0x998106968e886ca00998cd6fe44799f2009994b9544403ad60095c05ffbbb344920097014649944cb8d009713fab87c7e993008f00c55f5e5a82e0091243258c5e1fe400917644d842d9d0800a3342c9064e2832009d8322d6d3d2f7b00a16ed25e12d8ea9009bbbb5fbfe688ee009f7b10a62dbde08009999f1ef36deb58009d41a01a2159ff900971fbc04a3c6d1300995de52252091e70091aa52a81484e4d00911f4e42f06f1a600877f3198e87bc89⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105282,0x95d1f2012f9a28c0095df2158bbdc26e00000000000000000009321a15225746cb00934946387acb66400000000000000000008ba6d85dd0c791f008d98cb10d676522009f6b67eba07cb1b0099c7fb0352b37a0009db04d338e84d38009905936e4d05d22009bc1b3029b784230095e82d4681f9d0700998870be5034b290093633f64751ef240095d50223124af6f008f168ba3c1cf34f008d86a509a6408240083f32bbbb7922af⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104723,0x93197bbc73a67070000000000000000000000000000000000008f75e01c346de040000000000000000000000000000000000008924189d0d33135009ba50b278981c6100970852323be656d0099f78d0a173e3de00953155f2208639b0099084470b657db700931f957d46dd9500095d30638aac53ff008fa0abfecff5c480093183851fa99765008b17e1c86821c280089463996700ce54007baf7ba96270df4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104564,0x97dd736c248dfbe00932b93515b88cb000971d50072abdfbe00915968ab902acd00095293b8d5de628b008f404f5b929b7710091fefd5a8ff3305008bafadac44b0152008f154e1856bb99d008568ceb83ac14f2008133645d484fb5700750b0c6a0380831⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105796,0x8b2c656d47ba15b008b3b34b6702acda008b439759d808aa5008719d4a558a5ae90087635eb8f5323d8008787932729ef7e7007bd073eecaa2606008112eb38f3cf8870081777f61e3e493500950984bb8b3213b008f4b8b9f5d6227c009337b4a5a2f49aa008d7596bbb65d7f6009138c11dc19e3b1008b494e06d8c3883008df33bd1db2cd9200879e728038617300089c3aa75cbfe01f0081b2f5878771d830077f142c3827a45100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107721,0x873050b44a7675400873dc6e0f1907ae0000000000000000000831eab728d68c670083679f059f7380e0000000000000000000775dd8785f7cdec007d1b7cdb00f7452009117a328bb6c27c008b5a867763b9ad7008f41e8f4bc6578600897e1c365813702008d3b9a6bc91eedb008746b6e4a70aa090089f228d62f6931a0083949eb0aa7f8480085e51604e754fb2007dc0e6142c2fa030000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108973,0x83365a1fefdc4ca0000000000000000000000000000000000007f3d5cde056971f0000000000000000000000000000000000007368bff57ad3389008d1b5adee997d0c00875d67d29032cc1008b428328b40cc4e00857cd1aae6996c3008938a2ba5fbf7da0083411ceaf80fa520085ea52d2f1edab6007f8159bcfb4705d0081e1e3f788227aa007952e72ec1a384b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109933,0x89183abd3b6dbc0008358413568092cd00873b9806851f4eb0081728ad15ebfca900852c5db07111b41007f2fbe0980b1c440081c4240d2256070007b44259da3a09a6007d87ee8d4d47606006faf44a58e781930000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 501351479763309205384828843375566996629553992299826584408710740

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
