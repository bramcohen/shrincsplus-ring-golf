import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,64,27⟩
def factors := Factors.ofNum 4270 5170 4433

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d344be6e6c093d900d344be6e6c093d900d344be6e6c093d900d544be6e6c093d900d544be6e6c093d900d544be6e6c093d900d744be6e6c093d900d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨50,65538,0xd5d24974e085ccc00d5d307d854f1e660000000000000000000d72db91b671665200d7304d276c0d1e40000000000000000000d74f7f83f2ebd8500d7634f596fb21b500d90f97ec2c7b3b100d507ed5f40475dc00d96a83fe1a902a800d5606d1344b8daa00d9e35ea5b83333600d5d3898e322809800db416ab90564b5400d731efff01aaf2600dba399fa8a4906900d76f6f5a9bcbab700dbc05b091cc9d4500d1f86f1411046130000000000000000000d721abd8a7e2e4d00d72224004c0c5db0000000000000000000d77698fd459470500d779da1af1585ab0000000000000000000d79f03c5361c24700d7b805798d39e3c00d576012ef190e3800d5481efeb737faf00d5f32aded7e939b00d5b60ab3cff619100d74ca581f38b97800d72275dca277d8400d7b9cb9a415bc2f00d77beac54e1131100d91e791a42e435c00d7c7535f0803a7e00d91e8a5ccd68ee300d3108cc5a8d9e10⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨64,65538,0xd734b2f0acabe6b000000000000000000000000000000000000d714f6561ac3a8e000000000000000000000000000000000000d51277c6c369a2e00db32222b9d9470300d7196e009d8e8fb00db4ce6e0c2fd62e00d73014e0325548b00db5c26bc606f8f200d735a7799d4691e00db5212faf05c93e00d719432f1a329d700db0b44249fc4dcc00d53d444692fde6800d72eaab437293fe00cf67eb2bcb851e4000000000000000000000000000000000000d77f7fe510ee890000000000000000000000000000000000000d757a285f7d62f6000000000000000000000000000000000000d551017a752350800d7aaa210c390da100d75de52f852e42b00d7d08ed47a9f03200d779f91f6c84abb00d7e694fee46a54000d780b48c699fc2600d7d99b289ac8ece00d75d10055d3f1bd00d775b84784584e100d58706d9480554500d392cfe22f7476a00cfafd7b82cb22b1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨174,68897,0xd7c48cdb2af3dc700d760bac51dd4f6800d7a52e81117916d00d742864348efe0b00d76dbd251b0b7e100d70973096275ed000d71c61376dc6cfe00d56fb1cf5b043c200d553d22af2b7ec400d32cff32e2aa51a00d1062b693fc7ace00cb70b2b2818fe9e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨343,75925,0xd5009096d1b775800d50542eb68d4a5f00d5085893680200700d306f82435b988b00d320f76957a5e8f00d32fc77e5aae30b00cbda92d827d87b000cf2250ff85151a400cf7f7dfb04d2a5300db0caf876a4e7b900d5c6a71ddb2e4b900d9c0f80704145fa00d57435004ec56c900d9577872507583e00d50a7290353174800d7cb798ee46a8bb00d3392dd018e090400d5c41ed538c81a600cfb884344d10d9800cf93eecab3fde5500c70ec0b9aedbd0800d3fdba0503a839300d5038f5718f14d300d506a4ff181ea7a00d304b9b68ca1eaa00d31eb8fbae8e4ae00d32d8910b19692a00cbc931e14df4dda00cf1df8c1ce9c32e00cf7b25bd4e59bdd00d77c9547325d8e600d5c3f7fcfe75bd100d73f2e49f238bfa00d571fa1fed864a500d5e9cfcb6ad0df800d508befbe54e1bb00d5491f057e2fa4700d336ef626fc8f2200d345071beb0d45000cfb42bf69697f2200cd0f6cb2aa6683b00c7004bdd72d026a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨495,80929,0xd1b878e60bebb7500d1c0326ed7d7ef50000000000000000000cfa25ad8634235700cfc8c77fa19ef750000000000000000000c97f5f614ae1bca00cb85902e8b4ea0000d9117886776269600d3c3ec55a52d6f000d7abc676e101dfd00d35941e182269a800d72f73a4013332500d1c589d98a18bbe00d575930915ed1fd00cfe21d6467ec46700d34addd1f164ee900cd12b58f5188f7700cb7e3f7cb517d2500c3506e94033e5460000000000000000000d1b1cf5733a5c7000d1b97ecd60792810000000000000000000cf99b5b848cfd4e00cfbff4522a620900000000000000000000c95f630e9fc9cdf00cb743b6e631816600d58511e22e4675a00d3be41f6f634dbd00d5319850d4997f200d354b414e5b8e9b00d3b2d7569fd9d6100d1becf5b468e6d700d30cec549a1dd5600cfd92cfdd56069a00cfde57b0b40ea0200cd09a259cfa9d6e00c90b3214246d01a00c3160638c536687⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨481,84478,0xcf548e504ba4791000000000000000000000000000000000000cd3491e146f44d0000000000000000000000000000000000000c74c327a7a5badd00d5dae4eb147b4b400d18216788e9d70f00d5630ea8d3b0a6600d119138e436395100d3dc537ca8fc10d00cf598f5c6f7ec0000d310e6452d1d56e00cd4d0138b491b0000cfafcc34af856f200c927cbbc17c03ff00c7da35dc9751a2e00bf5dc315e08ded6000000000000000000000000000000000000cf4b31b22eda2d8000000000000000000000000000000000000cd28c82ab834021000000000000000000000000000000000000c724f38356e320700d352d02f4a0741a00d179da2b4f5179100d1fd0690475447500d1128cba444f05000d15693181ef285f00cf50234eaff00b500cf8aba065c3367600cd40eeaead146e000cd3a27da302853600c911e9175f92bfa00c54d9f68addf30700bf17b5a55b1f44a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨430,87544,0xd106eaed656e21900cf1cec94b10cb0300cf7c630023831a100cd8c20493bfe7a200cde678cc8e6e17000cbc51957816ecb300cd04aba13ac17cb00c980f8c2db0c04500c96e27ffc9f2edc00c3d8a54de30fa2800c1821835712c9bd00b9d8731a6240abf⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨293,90623,0xc90522db2b165dc00c90d272132c412100c9126b0116a319900c54edc9926936c400c5854c923539dca00c5a451192d38a357ebd835c1ae47682a00bfc18b792f3dc4100c129ed85d9a71b000cfee12e2edc089a00cb86745088d93e100cf549576654fab000cb0397bb12d223700cd98084c63f117100c916014d5af96c400cb8cfd146750fe100c5b7ffdf479e2ee00c7d71d109fd75b300c156b315771850d00bfa59353bc49e8c00b75f62bc30e9f9a00c905c84ec18656600c90dcc94c9340ab00c9131074ad1312400c5500bda8e0391a00c5867bd39caa02000c5a5805a94a8c8b7ebd8a65bb5b4030d00bfc3de5339e0e5b00c12b16f2def8abc00cf3d78493a4a25200cb87455b441ccea00cdb86464544137000cb04249cde237ee00cd0929e433cfd4c00c916a6c0f16964e00cb04a24b35afe0500c5b92f20af0e54500c73c8795694bbf200c157dc827c69e1900bf1851d40ba6f9200b762d5ed75ef4c0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨374,92959,0xc53ba5f3ac27e6300c544becad5f80cf0000000000000000000c1a686ef548677300c1e5afdbb6730be0000000000000000000bb54237f7159ac500bd39b25595daed900cd38d2140e9dd4b00c7e95188d771f6500cba4ad60449ece800c73d1765e4ccf6900c9ec418f36c506500c54b13c93253aa700c7dd7cfa6db686100c307e167c9d4f5e00c534ab3534507c000bdb69b9775d624200bd31cdf25cfbb3700b3e93cd0c5fb0820000000000000000000c543a622a0c77d300c54cc2cd42de9df0000000000000000000c1b4a77ecf6215b00c1f3e8bb198e6df0000000000000000000bb6720c1fae7f5c00bd48cf3d8f9fc8000cf61d51ecfc865b00c7f4315bf03defb00cddbd45b339de0400c744331ffcbfde500cd166573c6b19d700c5531a66ed9fcc600cb0e0b56815c61f00c30f058e37555c500c75d22e75dfc49600bdc5f090b3741ec00bf59e582734c73400b3e2981c92193b7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨808,93843,0xc185863c6832faa000000000000000000000000000000000000bf1be719b321b62000000000000000000000000000000000000b92210db899fa4900c97c623fc8ada4000c5285534a7c93ca00c7fbb04db531fe100c37d9c3e26e353400c7281e1cedc4d9000c18e1c7076c311700c5213d0def20ee600bf3d52bb79447ee00c17ea46bdc5e83e00b9e42d401bdd1f800b9798873ac21c9d00affec3bc2b8a183000000000000000000000000000000000000c19a150b8adc649000000000000000000000000000000000000bf2fe77da203972000000000000000000000000000000000000b94e70301c9ac3400cbae40e1456ce7a00c53573e14b77f6300cb1f1fcd72a1adf00c38f4354fbecbd400c94ef08f98b0f7a00c1a2cd098286be700c747289f12caaf900bf51b7d7e3a6b6b00c3b0ceda4072a8000bb0c56c65fe79ac00bbab07675662f7e00b14d1ba3985e6ad⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨897,94081,0xc902f1ca36bf50f00c17dd0f650607c700c758b228f007eeb00bfecb86800bd65500c59054913b5e24c00bf021e9c9d0606500c382024f21cec3f00bb96d59aa43b25f00bfe962abdabee4400b721b5a42d1e4e000b7cb30be884ced800ad67fbc8e0dbf41⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨530,99357,0xbb4df14edeccaff00bb584a6629d818100bb5f163f0b5d0fe00b7a48137884875600b7e30672ec0406700b903530180e71a97eb12dd059aef0c2700b32e1d8b531062e00b38b9b54dd2ee8400c3b1cf45047f82500bf28d4bc05f3cad00c31155064f32cf500bd68d2076cc880900c12c7c5cee3da1000bb63b797ae77ccd00bf1204c2518e35500b90ea07aca91b7500bb48fda930b845b00b3c4d3022cd7eb600b36148847dc386200ab0a84cc38abc5b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨319,100268,0xb7a630e7abeb5c000b7b1dc6ffc06f150000000000000000000b519d9a769375cb00b53f8f2517fcd820000000000000000000add7c2ba3e7367300afa8768b842bcdb00c112979bc1e1c6600bb71970df494b7b00bf578d35eb7807700b9bed3cae7f8f3b00bd79aaf913b9a0e00b7b9fc3047e563a00bb5f225f310841900b558a230487c2cc00b7c5b0d287b1a8600b1257306cbb5a5f00afd35fa54c4cb0b00a749f2732bb3d89⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨369,100361,0xb512c2139544a57000000000000000000000000000000000000b189b32e7e17f32000000000000000000000000000000000000ab91a206ad131fe00bd5c3016dc7a17d00b7d0e089755b61700bbb3f3afab119cb00b7199f95c34307e00b9e17f79980906700b51866dd829d36500b7c301c3ee4128f00b1b31c95fe9fb2800b523dab82b89a3300ad496f9cdc33e2000ad227edb6fdef0600a375ffd6ea224f1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨439,100637,0xb9c0315c9e5a05900b52839622784f0b00b91787482f5dc0f00b3654dd065ec00600b73263bcf5955e200b15fac90cdcaeae00b51907728acee1f00af045882932df1200b1573fcee09591e00a94d5e5ffed291400a94ff3907eb0614009f800a85dfa03ce⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨295,101822,0xad92f135ced2e9800ad9f62f75a6929300ada78f47984ca4f00a9e8d8c89a472d900ab193ce7c2547f400ab2e36dd51c1bca7ea3468c3a157c84200a54e0344b73a5a800a5b5359adbdebd300b7214fb01160ef100b1789fd51d25abc00b563af63a3418fb00afbea7ae648e86700b37d3d4d362c4f000adad20c240fc51f00b15199de56e74e000ab3b8672b62019d00ad83f239cd7add600a5f45dd8c2d051900a5969282ecb78cf009d244d2d1b2485a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,102749,0xa9fa8cf28f6f99c00ab044ed813f24660000000000000000000a746f5658b8b33900a7731cb6ceb90960000000000000000000a11291cb2227b3b00a1e1ff3f8724dec00b36b405d8b5feca00add3c59d0fe7ccf00b1bb5b8586966e900ad13b25384c0ad300afdaa24d2ed5d1700ab093419cd9caa400adac6495a35814e00a7907ac9ff44c4200ab0b648c6d8138900a34ab2a9e8218a000a319fa367110005009982368dc16c145⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨334,102827,0xa748d42ed9c2344000000000000000000000000000000000000a3cb7934095a8170000000000000000000000000000000000009ddd28c906a709b00afc9b67b3ec911800ab24a8efb9bd14f00af17a28bae04bcc00a959e9279232f0200ad2d249c865aadd00a74f9ce3bc5dbb600ab12ef4b20dc6c200a3fbce91e33590500a75bcc9057ae06b009f7d7a16381bbc0009f67cbce02b607a0095c29a71404465d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102948,0xad24fea12f8e26900a7737df63323b3c00ab655f6f4607afb00a5b62cb4c17991900a97f381e152e0b100a3a61fc230ea9e800a7589bb11a6b69200a1335d0bc3dd6fd00a3a021b35915d85009b904ebd3656826009ba746c1b48a3000091bac768f311531⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103584,0x9fd5730ad338425009fe3bff17459d3e009fed4b0b5d6f016009d18329b34cc2a0009d421e5270940c4009d59d12ec6ab0cf0095033879dded1d9009768405cf175aef0097dbce801e4704e00a96854fb6053a1e00a3c6fbd277013cd00a7b2b766d4df0f900a308b49cdb8618800a5c9754e4d0a193009ff39cf14a108d000a38de67b7ff0bec009d68b5e8e1ba1f3009fc0944dfaf929e0099128c6ae6377d000972da1fd5590e1c008b0933ba9b192f4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104211,0x9d0cdc6e80cf1b6009d14e0fe11e4a5b00000000000000000009946252a4b64a1f0099781498897239700000000000000000008fcb48f72a3825c00937a1b93638e27700a59d2f258a2cea100a103e48b209bc0700a3efafb8bf8d295009f2ce0d65a706f100a303ef53a9b10f6009d1a61164e0cc60009fc82a3c94baec2009998cdd0f70a125009d0b403b344e590009520d24d0acd385008f710625379555b00835731ca89e8396⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104497,0x99340ce7fae31d4000000000000000000000000000000000000957f01944fc4b670000000000000000000000000000000000008bce85e7e9393df00a1d472ffb3e3cc6009d264b1d423300400a117fc195a2fb15009b535894968cced009f23d78f0c1748300993b416bc9557a9009bf85335aee180d0095b30f04ad774ce0099178a99ea334ae008fba6930e99c3c700873e26ac468a23400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105426,0x9f04cb4507e8faa0099467703e8a3090009d33cbf4167fe870097726963ef2b6f7009b389a826ee6a3700954adecc0b5f7120097fd161c7de090400919250dd88bd7070093dae9f93f2fbdc00890cc49bafea2070000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107914,0x91160bebc1390c20091255833a31aaee00912e019cd30bf2c008b9c560cedc1200008d12b48ffa9123c008d34728f306e0a4007f4c19d8b31c3b10083961c0e16fdde1008515fa028775efd009b145519a02e03900955685baa1e62e900993c0cba603e5e5009375c62428110d800972e71444c7c169009133e882ea8264f0093b68722a2cfa86008d49c3a1308ae10008f208cdbe80b4440085424517ab388270000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111253,0x8bea32361d076ef008d022963ab73d640000000000000000000874bff27b042db40087ca8715c680a6a000000000000000000079f44e17bbfe623007fa2c47c503583e00970c465d435d28700914836e488d9d27009528831f2299643008f587e0541d71f200930f1a1db146337008d0ad1feaab884e008f78b2b66d7bc0500890c37aacb2f362008b0b584dc5136d900814c508c929adb80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113910,0x87acf5fd5c8097f000000000000000000000000000000000000833b50eb489ba580000000000000000000000000000000000007701f3105ef67d90091e546d24aef6c0008d25cfcee29c7c7009105a0c32cbfeba008b2c2ce4ef90f19008dd0aa8df48363d0087c00f662e5f67c008b3bbdb0aafdf9f0083a88285f10f5650085da686268a6592007bf4a0805b283af0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115846,0x8da21c5e401bf1a0087f68b5dac65ee5008bba9fee7fab9280085f6eb312aad99c00897f36a49386f6a008369eecb7ee3b460085f5458b28eab0b007f29fac3ec95c8a008166d7c68dceed90073345f6727fb2150000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 113017010259101965972506807104608378156698244145967873008536590253

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
