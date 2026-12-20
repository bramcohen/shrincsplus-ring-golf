import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,59,30⟩
def factors := Factors.ofNum 4282 5249 4457

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d349b4c39812b0e00d349b4c39812b0e0000000000000000000d549b4c39812b0e00d549b4c39812b0e0000000000000000000d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨57,65538,0xd5d0021c7a124a7000000000000000000000000000000000000d72e2d221524fda000000000000000000000000000000000000d7600721297fd5900d90de125e180b5c00d50644525e933d600d968383817389de00d55e331f289064b00d9e04140cbdd42500d5d083d257486da00db3f3b04cac341a00d72fcff9aac2d1c00dba03d252e2dbaf00d76c2722559965c00dbba0cfd6ec8d3100d1c6d3062e4d0fb000000000000000000000000000000000000d725054a875f5d8000000000000000000000000000000000000d77d69cec99a342000000000000000000000000000000000000d7bb386356df16d00d57952b212c23db00d54b702f8b607cd00d5f795cc966985d00d5ba74f870d55d300d74f8d60badd95f00d725586716c4f5c00d7bd7d5ab68a0b800d77f828d2ec5c5b00d9208001fada42200d7cac226d77299100d91e8309da5d4a200d1f11ed180215b4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨159,65538,0xd7a0c37e0d9715f00d758116e8ad7c1d00d7c53b76b6f25c500d77330245a2c6b300d7d9ad3c2dfb61900d778c422e4a197e00d7cb1549e240a5600d753b9e47ffb3f900d7658c5ecc882e500d57086dd281662d00d354717dc1d159300cf5afe104f47442⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69094,0xd5e94a3c22ead5c00d5eff4c3edd110000d5f45590d3a690600d5263ff49e6cfcf00d53e44ff476670b00d54bf4a320dd1d700cf50467028f3b4e00d17a537e44ca1dd00d1ec67feabdb15600db8536555d53e6000d7547c96021ec3800db672e2c9a19e9700d73562cdef3ef6800db33f7ab2dd495600d5f75128d68449f00d9d3db430a0ac9300d554a3ebeae1f7400d90c3ed69c5ba7e00d3191cb2483e0d800d34ee041a0a99df00c95a0c6a6f8806800d5e66c5b48293ac00d5ed16e3130f75100d5f177aff8e4f5700d5241684895d9fe00d53c1b8f325713900d549cb330bcdc0600cf465831460060f00d1755c5ed35073e00d1e770df3a616b700d91612cd265fd1500d752add46882f6f00d90163f60e26a0700d733b73f6e03c9100d7baa10d7b90faf00d5f47347fbc2af000d7518c882fd4f4000d5527a7bd5d29a100d5839c7b5c9cc3a00d316a1228f8138700cfbf399c263027200c94585a81197762⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨604,76369,0xd3ded5e586eca6200d3e5c3b390a82f90000000000000000000d1f40e8768aa80300d30dd5bd7533f2f0000000000000000000cbe404e4b4d2a9800cdeb53c4886bf6500d9f7ed0561b482400d5a97c555bdf32c00d9a27485db45ca400d55a09ec6496cc600d93db37927c33fb00d3ea8a79047cbe200d7a4db44e614ff400d31ad7f579aaf1100d593db7d3af3f5200cf59adf3354af3600cdd086b5bf042cc00c59780caadfcb0a0000000000000000000d3d867d3183f83e00d3df4d24dc1bef70000000000000000000d1eb100ea66518d00d3094051cc5f3300000000000000000000cbbfcf8842e5f6700cdd7b18f49852a400d76a7d8a38a1ea800d5a4aeea2b4b60c00d72e2cdaf5b612a00d555f019f9d959e00d5cc31fef566b4400d3e40e225b7574700d5322a9e497afb100d3163475f2c33f900d326b23f2168b8f00cf4f650979a219d00cb471982950102f00c54c1bdc209dd28⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨485,81612,0xd189af96c74fe06000000000000000000000000000000000000cf7647189d0c401000000000000000000000000000000000000c99205e0cc7da4d00d7f36691f5c74ed00d39b6ec3f3d4a0000d782b16a507c48e00d336a88ba2b290f00d70dac9a739d40700d18ed589153f1ab00d54171a719fd13e00cf9137b2a3ec20d00d307d31c12995f200cb6c78bbc67a2d500cb15e43127b1eec00c18fd4ab188bae0000000000000000000000000000000000000d17ff630d3f0b05000000000000000000000000000000000000cf697c25a14050c000000000000000000000000000000000000c9655aeef40f2a600d568dfcbbf411bd00d393821a45a71da00d518b2ff6a94a4b00d330269f5a6ca9d00d388d8fa38458a800d1850d7c2abc48300d1d6e092072e17900cf842241073706100cf849b47ffb659300cb53918bcca698200c78b3cfc033318800c1438952fa22634⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨445,85852,0xd32c946f86571b500d144c5269612dbd00d1bb4a99d6e3aef00cfccc327133caa300d12163bdbe423a200cf0db7cd4d96f6e00cf3c1a379dc571d00cbd4384ad79d6c200cbc0b288bbf5a6000c71a33cf2b6ae5400c3b6e8f2d29b2ad00bd06036091e54ac⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨307,89707,0xcb38ebd436dc91700cb4277289227e4700cb48bbde0f67acb00c7900cf79238d5f00c7d24285dd2743400c7f7fc26094ab9974bfb0f0288a4d86d00c305f6aaada2e2400c35d523fdb008dc00d320fec758c6f7700cdcaa5990c4358700d19259ed8570bd800cd33fd452945d8a00cfe6b2d47bb703d00cb4d012516b1df600cddc72bcd3c968200c907f6440900b7b00cb187fa0c87179a00c392c8f2bc46ddd00c1d0719d9307fde00b9781d99c49a39d00cb39b09d8a8128300cb433bf1e5cc7b200cb4980a7630c43600c791782d17672c800c7d3adbb625599d00c7f9675b8e7910274bfb95494839ea3300c30755c1dce631000c35eb1570a43dc600d1764a7a80c5c9100cdcb98a8eeb33e000d106292d459653800cd34a30317ca80800cf3eca5724ecd4200cb4dc5ee6a5676200cd3b5a995a59dbd00c908abdecb97e3100c97c76998ba42bf00c3942809eb8a2c800c13763f307a046900b97bf314735fdc7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨420,92590,0xc777386c768580200c78219039f7c2c00000000000000000000c3eff64a95224a200c51e19b530824ce0000000000000000000bd69d4ce4e5957c00bf65033aaa7184200cf723096b9214bc00cb21fe87aa4f79b00cdf36e92ff8a90400c978f09df931c8900cd24b14132ef22300c789ab0e6af86c800cb1b36b7b16139e00c53780badcc0ba600c7697f2e169e39500bff8f57399beaee00bf3f2fc04d0464200b5ed62cdc399b310000000000000000000c778d93bba6d24b00c783be5fdc35f160000000000000000000c3f239885f11c2800c51f49e3453a5380000000000000000000bd68c9fbc7ae77400bf662a5f8111ff100cde085db39adf1800cb233518a012c6d00cd462eae4a83ce900c97a8393c881c5800cb8011c1cdc5f5b00c78b538457b830900c976a821995333b00c538ba261508fe400c5e4bb5af6b154900bffa5ec77895a4500bdaef96088f1bf900b5da1a912a7e488⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨458,93849,0xc3c8b1fc5f0ae9d000000000000000000000000000000000000c1477165ef69bdf000000000000000000000000000000000000bb32b96e136674c00cbc124d782dcdef00c75de24a2a7a5c200cb2b73fbd46210000c5c1e3a19d2b71000c95c3a3b929298400c3d2ed80812ca4d00c751ad9371d837c00c16f6d2404950b100c3b712d445b0cdb00bd0dc1e08e9653f00bb84addbe44983100b31910566f5d406000000000000000000000000000000000000c3d3fe1c7bedf8c000000000000000000000000000000000000c15129a9a474bbc000000000000000000000000000000000000bb443010888d69f00cf002e077c0002900c765d84cd4c239400cd5599a6de1e7d700c5cc263537a1d9600cb8d3d4dc50bca600c3de42007d677eb00c98134899a762e500c1793e978c28e8400c5f4df32b61fd7f00bd1762625c7a92600bdbb62743f42fbc00b314d97b04b13b9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨981,94324,0xcb3116aa5beb56000c3b1b49959e224d00c994abe1d31de4d00c315bba2885728a00c7d3052ca16a60100c11e9fcc3f3335a00c5bd5d21413fc3000bdb57d044f0f80200c313cc0b86812f500b9186547b65214a00b9e9af6da35b60b00af3ffbbc2bd9a65⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨588,100204,0xbd6688d0a2b992a00bd721f520e7832600bd79bba2f39a87f00b9ae0ec87d795bf00b9f1aad7bca5f4000bb0c185e95346d574b31a2f0b0841a4c00b5206ed0d6a1cc300b57b2c40570dc2600c5e457256225da200c14acdad7bf816600c52df804385446900bf8d29b58eb3f9f00c3466fd47a4247e00bd7eeb02dbfaa4c00c121a7ecdfc69f800bb18515f5000b0200bd48cedd5c8942d00b5b2b4dbf598baa00b541eba90bf50e200abd6d61651e3d44⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨312,101336,0xb9b341f09160a2300b9bff8253a66f830000000000000000000b7152ff9b82861200b73cfa0a1ad871a0000000000000000000afb27768ea8040600b18c9590457b42000c3284102a5964b200bd8d1de35c3048100c16dfdc9fe9ba3700bbd92b23cb5dc5900bf8ad6a581b057000b9c8d2e526dd6fe00bd653ec93b0178300b75776e888b9b0300b9b9ab772a0d48c00b314ab0942cd81b00b1a34bb7b2ae51700a919ef5bfcf2c60⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨370,101490,0xb710f038c76753c000000000000000000000000000000000000b3785af0d996892000000000000000000000000000000000000ad675f4c0b0ae7600bf6901b4613614a00b9dffb042bd1f6a00bdbe3105d5ed9df00b91e90869642f5700bbe3f992bf45e2800b716e453f5b5df000b9ba94b28126e7600b3a305fa8fc85c200b71487152def16a00af2d571190ba7bb00adefb6af702fce100a534620cacc4ba3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨450,101696,0xbbbea9c569e464900b7260d64f8efe1800bb1344519183e5c00b55dfd65cbeda8000b928d2aeec342fa00b3516df516d821000b70a68cf9324c2600afe40a5d5cda27800b33aa92868094bc00ab22e08d31141d800ab12c011382a3ff00a12a10a0aad4b53⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨307,102813,0xaf7393010790e4e00af7f83b891487f700af875b4904a376500abb246db5c96f6500abf6b91e3c877aa00ad0edc88210363874a50633216ff75de00a717132c17a9de000a7711e33929badd00b915799cc33336c00b367c7e179d707900b7514e2cdbf599d00b1a54d30fa7f5c900b563d416c1510ca00af8cb3067ad762500b33426ef25122fb00ad1b3c42352ce6100af5439261a024ed00a7a8399f88e824800a73d2a30a770448009dad228f9f2f461⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,103729,0xabc2437c238a98c00abcf694cf647e560000000000000000000a9173146fecc32200a93f6e14a5941730000000000000000000a1ad932272f95f700a382765dcd3e82b00b54fdab41e8304f00afaeae0685842bc00b3955e56313679400adf5534c9b1dd7700b1ab1f6eba7e0ac00abd89199acb102100af790a48b9f07e300a95a37af1f0bd9f00abc541d0a75300600a50e54fdda0c45900a3a7b525d3c4cec009b11cf519ffc7dc⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨343,103829,0xa919cfa27b66e67000000000000000000000000000000000000a57af280d8b96ce0000000000000000000000000000000000009f663854519910200b197e8774b458d700ad03ae50aacf94c00afecc3da0a7cd6100ab2f042fefc7bee00af05120bef04be700a91ff82ba96527e00abd21585316193900a5a60a08122cb8e00a91bf265dc9ca3200a1283400cb4c48a009ffd5719ed4a5bd009730e3e80aab2d3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨417,103991,0xadf74be08d0ae5d00a93d925de0b65a200ad2f54081e0164200a7719b9ed8993f600ab3fccd983059d200a55c5d7f62128ee00a918a56898c06f600a1e8c42c0c154d000a544a83b24174b2009d2408e6f6bc72d009d1dc54d776633800932f186a5a00d46⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨280,105032,0xa18149a862b9d4600a18d9d707c189cd00a195b61106cba16009dbc1cae9d19000009f009d02407fca2009f144db829f23b474970ebed137705f700991c512a28e44b0009976b7ee6d4cece00ab3848464661e1200a58491e6f20886000a973b2fe1bf12d600a3bd8eaa066939b00a78021c0113079200a19b3a222bf10c900a54671b30c0f9e5009f20cc5fa2fe0b200a1641035029288b0099ae0b7f462df90009951c3f4825bb39008fbb9d43ab11dcd⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,105812,0x9dd67d794346ddd009de41a43dc161c600000000000000000009b20b4d13b37bdc009b498f9ba379eee000000000000000000093c387eeb7343d900958ef104f2b7fb800a77a97b2b3085ac00a1d27963c8af67800a5c02c8bbd905f900a10a5b5d958bb1200a3cfac1cc2bd732009ded9547f8d911700a192c01f50c1254009b64c0996ad7bae009ddeee32ba01c4f009715448f3a316590095ca60e486b484b008d1febca1a03fed⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨317,105763,0x9b291c5576b21cf000000000000000000000000000000000000978bb7d988fa826000000000000000000000000000000000000917bab770521e2500a3cdd51e981e8a2009f1ada07fcf492800a31200996fb8b81009d4451d1a8c78b000a11d901fc0c3378009b2f854a44456a4009df67c99b8b48770097b7bcb56e019f1009b2f342f80f79ca009334cf3c682735e0093167542218f356008944e0d7944041e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105812,0xa11eb4f429857c3009b5c739e96deadc009f53d484b938c4600998ef70569403fc009d60d6078741513009772d514c3520d5009b31a8965c61948009501d029aa9a03e00975f2a1c90dc460008f3743950fb5562008f3c3ae8f53655f00852fde37a57fc79⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106457,0x93a2b1842990bcf0093af41960ed7a8c0093b7a3d45c7bf8d008fea1b3d0037262009118374410270aa00912c1815318bc6b008925408d32b1d3c008b45f6bfb6538d7008b9fd0b2874adcb009d616f35caac4980097ac7f7d93ba391009b9f52acc76e7160095e549cfec9b8690099a9002abf26cde0093bd31239d43b56009766d64201a7e5d0091389628244403a009389c016188d492008bd8cd93d6dae97008b5791b6bfa43610081c1b81496da469⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106682,0x8ff06631d8d41f4008ffea07eb7fa5e100000000000000000008d2ebae63058a91008d5961411bd56990000000000000000000856748aa460c60d00878d74254c17eeb00999d0918c5bfa470093f37f903a7cfac0097e4572bb9a612700931a9c0496aeeb30095f12bc2d0991a20091043129837681e0093aca41780926fe008d754eff274d61d008ff84bfadec42ad008918741d50069640087320c8ecb7b24c0079a1d074f6b2dd0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106466,0x8d2179831ef343400000000000000000000000000000000000089709d8a7ecaab1000000000000000000000000000000000000818adfd989bf5f70095d434e80217c9200911b02de8f6c6140095132a8be6a07b4008f4141d79ccf5d800931b53167390042008d2802a86a79e26008fe8cb7e710a98c00899e3b5e884bb67008d174c739766b160083e31b25fd8ac9b007f3771ab2ad58c900731526964f3ef19⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106811,0x93085905c0774e6008d3f1ea54e5fc44009134a4f02be5f23008b66ed17fcabbbe008f38535f1d027830089419d23c0b7549008d013bbbc5d76a2008595f2b18dccad80087fe41ec23d0abf007dcfd3440f1841c00770b24457bd891e00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108766,0x851e41cd064148600852d2084ed281ca0085358be541955e6007fd84e3309a1e8c0081314f0a17c99b60081535b0559ae7c100751e8f98e0909a100795e6bc475560390079dfb78ac4a4250008f203e37f292a8900895952c2e6088f0008d48234c7a0a2ff008778429c0ef8a15008b3c04520a982b900853b488674269ad0087d8e78706cfdaa008168dd5bac8360700836bcfeca4d23a1007b1613f552689ae0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111489,0x810f5825b5c13af00811c75b49e8ffc300000000000000000007bb34dfc7a5caa5007d1bd732cbf55be00000000000000000006fafb31e108364600756957d8e11d022008b24349fbae452700855a67b541f923b008943af74883ea5a00836e113084998b500872d386283acdcc00812529180e038350083b7ceb732eb77c007d44a1ae3a828b5007f7031ff70b5bcc00771ebecc70a1f250000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113420,0x7d02462a8c4b64d00000000000000000000000000000000000077c6dd0f12acb0d0000000000000000000000000000000000006bbd27bc8a3b1040087186d0402e6471008149fd718e229050085315298564da7f007f5671f3a39b84c008317078439c4f99007d0c4fa39074f45007f93958adcf516400791edfe1e270a79007b5ebd636149d2e0071affa39c49de190000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114717,0x83043bd7dfc11e2007d30b8a22c414a5008117c8e8ec80237007b37beb6d5b7261007df5eaf4f734c630077db2f4e00026f1007b5e6cc564538e20073c3eb806a8383b007715eaca2d59b6500690a161fd6be9410000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 262024414583502667171703981310922287985764634436972294052949817

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
