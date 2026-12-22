import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,36,31⟩
def factors := Factors.ofNum 5217 9570 5878

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d52c8f91c6088d600d52c8f91c6088d600d52c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨474,65538,0xd5c25cacb6cf30f00d5c31b102b3b4a80000000000000000000d722a0a911cd44500d72534b516c3fd70000000000000000000d73eb10a4b142ed00d75280dfc7da71d00d90676afb46eca900d3fe3afc7dd9c5700d95e518943ca6fb00d554a473ac2461100d9d2e5f737bfe9900d5c39cc608716da00db35f69eaf0835700d726d78cac61d1900db9256f5ac2a19600d75ea0e0f3f401f00dba121a2694dd3d00d102d90dc22ddb20000000000000000000d904c10db04ce2100d9053042b7e5a670000000000000000000d950591caa7a3cf00d9535c2ff506b690000000000000000000d96ff3f8d9f26a000d98718f43005c6c00d74e841ca675e5200d72797b85b6ccd800d7be737b9466ff500d78a96fa5e9697a00d929611786f559e00d9057c067a43ada00d98a4c941e5070800d955457bee3f67300d9fc47ff7cda53900d99543178e9a63b00d9ea9cb44f1884500d1fd670ba33cb85⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨609,65538,0xd71989222fa3555000000000000000000000000000000000000d5ec27ba10e7155000000000000000000000000000000000000d39fb1edc21c36600db1bb9978889b0500d704ab2074e646a00db33377c6799ca300d718452ccebd53e00db3ea53f90ae8e800d71a75a3cb5180e00db2ff4d0428b4fb00d5f4792bafe9f9a00d9c70c81fae5c5900d3f21fdf42e7eaf00d5181a918aa50a000cbf55b7145a1243000000000000000000000000000000000000d945fb043099ff6000000000000000000000000000000000000d91ca86e824faa7000000000000000000000000000000000000d5dcfe4ca74a2b000d96e063966ad55600d92e0806ca63ccd00d98ce8df8892b0600d944a98ff6d52a500d99c625340f019200d9470f4e598827300d98a7660995721400d9218440e838d2d00d926f466913b12300d71ea4ee4be811e00d357ea7abdfa5a900cf18d9f546ec39e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨487,69640,0xd97079ac106c5e700d91ecfec939a66500d951f49d6ea10d700d901c6b06beffe500d91e4dfd1e1251900d79af619a1e361600d7a9412a5e486f600d709ee6945ff1e800d5c76460bfb1c1f00d35be8949b51d3400cf4f30e9fceb73000c96eee2523c3775⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨344,77563,0xd55d389c808b5ad00d5647e06a223cbe00d569448cbd4ec7b00d33e078f77953bf00d363a245558799300d3790f7068b062d46cb729dafb2bc3da00cf1ecc8b422bdaa00cf8a7f1d949f22900db91f20116d405300d7518ac3c933e3e00db470e940fc5e0000d70c23ce3f5395f00d9e07de021ef37e00d56c857273960a900d92ccc19b64455800d386a82153e8ac200d7039aaeba581a000cfcc6888e93f53200cdcdb5af3c7cba900c55615e513c023900d55df0fbb7397c500d5653665d8d1ed400d569fcebf3fce9200d33eec0522616d800d36486bb0053cad00d379f3e6137c94646cb7c8fe9a2b3e9300cf204a538a8586a00cf8bfce5dcf8ce900db07dd18b402ba900d752230d0497d9000d9af4e418fd738300d70ca06d62e7e0900d93e05bbf4fb45f00d56d3dd1aa442c200d790a7b9325ea2500d3878c96feb4ddc00d55cacf458a4f4700cfcde6513198ff200cd288658e83bdda00c55b48068ceb742⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨571,83164,0xd3091188a6c8dde00d30e7e478b0a5a80000000000000000000cfc2cfc3a26aae800cff564a0c646cde0000000000000000000c9187a95af0cf6300cb5eebe21a7d48900d96ed5d197fb72800d52c0a0ed4af18600d915cb60e0d990d00d3ba2d6e829b39e00d7787cbbfa8c33b00d31240026d8aa1d00d5b257587aa1abe00d10b6f28b2a307400d35a72077e5c9c900cd073fc5f33d29b00c9f3337979bc5ee00c17d6dba670d86d0000000000000000000d30a2d1d616a64500d30f9bfe02e5a1d0000000000000000000cfc511f034581d800cff7b91e2b246e00000000000000000000c91d3aae1e8736000cb616f79e32bc8500d7e3f8eb212a17500d52d2771be4c04f00d77049b9eb06f5b00d3bbdf9b3a4859400d5f4e4aebfde02600d3135f2cb45b98300d52298c98ef386c00d10c9f371317fbb00d1d2b838b22500500cd08a58decc350c00c9524d4ed6a2ad300c17cb5d34d4848e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨610,86769,0xcf710fdac66b7ea000000000000000000000000000000000000cd30373ea264e3f000000000000000000000000000000000000c5c82e7f622532700d71cdd3c44eb04e00d1ca4f2a797b0db00d59cb0982bf51a200d1422be09b39cbc00d509237e4366d6e00cf77649c5aa450900d31e9193855731600cd4dd724037049e00cf9c26f2ef79c7e00c7ec3c1ac01e95500c718cbf0404f94400bd68ed4ba293cab000000000000000000000000000000000000cf735714e3e2f98000000000000000000000000000000000000cd3247e327e7765000000000000000000000000000000000000c5ce1ce96e7e44100d578f29d37003af00d1ccf047e08b05500d5127ad3e10648b00d1440ff206db81100d361fe16415cf2800cf79b12702fea3700d18107737aea8ec00cd4ffd10a59005800cf17311b0cfe2cf00c7efce09f30652a00c58014efbd3666f00bd60fb6f3af6782⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨662,89629,0xd307a52daae3a4d00cf3e2126c29b23600d172769729be8fc00cdada158cdbef5800cfc6a60afc535be00cbd5d6bc222aaa700cdcb2ccec755f8600c972ba5f3ca127100cb2085890d2842c00c3674e3910c1a6000c177e778307111600b906e09fc6a6e4d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨543,92616,0xc7ec7062e084b9b00c7fd109396812d700c903fdf5d4a561600c51c0e6166854cb00c5507abb34430ba00c56e5976cc8e02f46bbdb6c52a4fe96000bf3b2f6409e7cd100bfaa6923a3bbc1e00cffe15c5604170700cb8fa926ac96dda00cf56e211bf0e25100cb0240f39e5b96e00cd8bf9a16bbe83a00c907b62f53107a800cb6c378348f2f1400c5814dce761629f00c77dc2c49665a7d00bfee7b4f6bcc46d00bdd8397bad4ece100b554da53573b63000c7f0b07342d4ad600c900a851fc6890a00c9061dfe05cd5b300c51fc084825142f00c5542cde500f01e00c5720b99e859f9346bbffdc2a11ff0bb00bf413e5f44aff2b00bfb0781ede83e7900cfe427cbd07079900cb9273a374d583300cf479f49477b55200cb041c277c5b5af00cd7c7fbc2409e4f00c909d637843874500cb621911d52c54600c584fff191e220300c77e9b2a30734cd00bff48a4aa6946c800bdd2d4ec2bc9c7000b55dc477e12ffac⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨541,95084,0xc50eadcaea7ae2500c5178b407d019f80000000000000000000c14109733cd9c9d00c17ac7b33b2c6690000000000000000000b96e6ecd983b7eb00bb90bbb869de37100cd283faa623e86100c7cb32eeaa0d5f900cb83db1e23cfc6300c72091ddaa3905200c9b3ee7b99e3dee00c51db90f2dc3bf500c78dd27f1048fd800c1a157d29b9125800c3ca9b69c5afecd00bd24d224327597300bb2833f3d9a0d0600b19783a87cccd490000000000000000000c5194c72bfd46f300c522367cfb18d810000000000000000000c15324cf6115f1200c18d2ee98daacf60000000000000000046b9d0920f2f1bb0900bbb4ae4ea916b3e00cfee34b52c846db00c7d9f9f1913eb0000cf43835c7bcee6500c72a32e6d0e6aeb00cd6b9d0388b459b00c5286cdde28335e00cb4bd37b8c0d61b00c1b3ef2b02d6e2300c77e86f191ac65a00bd375d9f2dc507a00bdee212afb3cd5500b1d713735100ada⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1206,96204,0xc12f5e5481cefa6000000000000000000000000000000000000bd8a5be07caf21a000000000000000000000000000000000000b72338dc948a62e00c948d7d310e2c1d00c3fb377a5c0dc7400c7aa331de37963b00c33bca5731d010f00c5dbfd2eb05f43900c13727927cd120c00c3b476ab22d96b900bdc425d10a47bbd00c10337bad0f456c00b91d96f204c748800b74494f18fca53600ad8fd37a1cb0c0f000000000000000000000000000000000000c14657765289172000000000000000000000000000000000000bdb4207e4422dfc000000000000000000000000000000000000b78bd329b13645b00cd124a45452da3a00c50d18e3e0c7bfb00cb637ef30624d8600c350479d33c49d800c98d0686598cf5d00c14e5088b07174100c76c0e9b6ee96a000bdef0cb4ff0adb100c3b06e2816349bf00b94f1d1f31b199100bb0ebc5c1cf7bad00af1aca8aa6c1d7b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1352,96625,0xc92bbf915e5361900c12f819c696bf2800c782b8adbf7a76000bf7ae809dd8f48f00c5acf3fa50b965f00bd77c0d8d1cd6f200c382cfcf16fac6100bb0e0533c78ee3700bfb3ba597b3fc2f00b53fae15286e11100b70840e12f8787c00ab0e317084603e3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨784,115646,0xbb621455625de7b00bb6fd0f8a568ae000bb78d6992e0595a00b759151cba28ca500b7970651a7be43d00b7ba5189fe40bdf46af2b9dbae43e64600b165ca156703a8900b1e3d4f8a7948b600c580cc0662e250a00bfcba681c58e1e400c39ee5a79e186cd00bddaa80681bf5c900c17d837d05fba0d00bb7efc21bf1f7c200bf1cc895a46f85300b7d0b6f7385d5b200bb071b5def542cf00b3187c499dbcee200b13fdf324399e5c00a748de7abe1dacf⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,113112,0xb778c144e59449f00b7862ef876234790000000000000000000b38b0ab3509eda700b3d006ff95704590000000000000000000ab950b32ac5fbdd00adb82fb5c77cc0400c17de6046866d4e00bbc414ddf17d9a400bfa50ad59841a2200b9de3e7037bfaf100bd8f0b3ff0a4a2a00b78f8ff2ab2c2a300bb38e84772b238400b3fe12bbf984df700b74229e2b344fd000af44ebff069ed3f00ad587c6ce9667c700a36891f3abcfec7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,111488,0xb3a4d86cd605abd000000000000000000000000000000000000afe54a4a4a10d8b000000000000000000000000000000000000a9326c3434b61e600bd8c0ccb4b1549900b7d47a8b0af0b4600bbbbb294528623100b5f8a6bea1834fa00b9adbe2066e996600b3b01d931f39b0300b759595167a1c9000b1157529ee0a36200b36b9daed53f8ff00ab3260262d42c8200a9797ac4db680cd009f5214469e709fe⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,110811,0xb9ab2d9bf96426800b3f6c1d2094a6b800b7e0f3dbaba2e8200b3100219f833be700b5d26740d198f2300afd04307bc7fda900b370b22e667c20200ad195a51adc535000af6a3265511846200a5cd0f62118cdcc00a569a1bf15eda01009b0be793bdf0e04⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨319,111666,0xabbde2b3b89424300abce505f18c5c2c00abd91a88ecf21c000a7a889dee61784d00a7f81bcf168b7ec00a912b9293230116469f2809fd007dc8000a18cc0d2fed358b00a30dbd23270fb7000b5d21182ae1e14e00b10f186af95d2f000b50353bdc908e6700af20f704a04326a00b1eb80e3acdf3b600abe07460d75d2ef00af7330161b2ae0500a9211bb30a0783400ab45b4a81064b6000a33969bfcade09700a14b2597fe68515009756cf1f3555567⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,112742,0xa7d94510be6e0f000a7e9d91d804cd760000000000000000000a3d80c46f685a9900a51794d13839dba00000000000000000009bbae5dc2578261009dedeb03e4e157800b1f163d39172c6a00ad1df27470789bf00b1126cb9fb2f1b200ab2e7125dec49ca00af03162867ab45d00a7f56afde9a1d4800ab8e3795702fe0000a534ade71ae330c00a78434e6c471ebc009f6cdf003b7f0b1009d8b02fec2c3d5f00938fcb4d3415031⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨296,113022,0xa504437610fde0f000000000000000000000000000000000000a11df2fbfd3d7f30000000000000000000000000000000000009958039fc0e5eb000af08f47d884039a00a92e549c4457c1e00ad242fcd890bf3c00a74016236a8d4f000ab1525f1daf0c5000a50b48d40995b3000a7afd5272d7f7d400a1493a78a22911500a3b2804adc4130e009b5a9702e41066b0099bc006f094d775008f7d91a6cfca2c0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨325,113190,0xab1d4c25c69a11600a5430af6da8ccba00a93a09c43acc9ea00a355525290f327600a728a902499868700a11adfba01a663400a3c6b21aa604eb8009d4a1b9e3ded75d009fafb6fd43b8f87009705c62cb65aa240095acd633c7b69f4008b30314e9db1f77⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨290,114267,0x9d0c9d92f55b89f009d16a014c64082f009d1d33100102f020097f199be4aef9c40099277ac6276931f00994213aa5670006468f5987ba6a126e00091c72cd906542900093349f22dc914da00a733bd98bb3aaa900a15861238bb10c100a54e722c7bcdd29009f663201ab71f6b00a334dadfa350256009d21adaa9c55254009fc5cf3044f9ca4009952f457fadb531009b83abed2200d900093663712a02e45f00918b131e1a8c61300878c85b3e209686⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨245,115258,0x991bc5690750456009925cd2d4570de000000000000000000009514c03975aaf26009547d5fed604a9000000000000000000008d05037639ead1d008f1da0715a10d4800a3449a5f879f7da009d6769de88b780400a15e4d939304339009b73a2899d05890009f4327cb3a2858d00992ccd7e87345ce009be54d17d4a721b009569f6a07ecdf5a0097ceccf15e152f0008fa3f534f070ebf008ddb2a92c4b238f0083d2271b3338632⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨269,115349,0x9537a08ec954cd1000000000000000000000000000000000000915009387311dfd0000000000000000000000000000000000008996d5b6ae032dc009f56dea721c010400997949d5fb7507d009d727f39f9253ce00978759c92a4dacf009b584670abe5bef009540151ad50dd68009906e86a57d3f18009182caab7e151e0009503dc29a76c2d5008b93098f62182d7008b0c2854899eb42007fc124cbd863ad0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115333,0x9b6f42e82f1251a0095918e7e1d7570600998cd0172e6083c0093a0795cac5b6070097700a4b99b76c3009152f5d12e659710095153eb63797af4008d85866d47accbf009103c543234b4e00087364893943d3860085f4855ed349310007b57a294076535e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116000,0x8d46dc82efd0d70008d52582b0909f58008d5a01f278ff4a60089334abb259740b0089686b271f6846c00898673c09759e1a007fc6cfb7999bc7a00832479c87024c6100837e0b464c41095009787c8266acb2ef0091ab589fd5d379c0095a390a0c99fd50008fb60b6abee818700937eab7b7faa971008d5f151943cb6b500911664dce7ba9c200899953a9cc2445e008bddad527b280060083b6da3304ad5dd0081c6f3f35ad1bf90077e3c9f5d50dbf1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116340,0x895c8e3d77fbab70089684fcaafc5f040000000000000000000855b918b4f895fb00859734c93a9b1ff00000000000000000007d50a8f7849d80f007f782fe7decc55c0093976f061fa03f5008dbbdc61493a3710091b3f588be67b99008bc750ff6d4f4ac008f902f0864115ed0089706738e0aefc7008d2c1bfffc8b3a90085be62c545a91ad008921908ae4d096600810a9fa34f23b39007f1f1e47c2f6b160075275d5348d95fd⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115746,0x8579ca3760725cf000000000000000000000000000000000000819ad89bc369fd200000000000000000000000000000000000079b19a0ea21738a008fa3dbb99308aae0089c9abf0d46652c008dc3d98cb9a28430087d911cda4ddb03008ba36830ead2379008583ad9f8b6851b008940ad0d63fd7cc0081d70080a01e71900853ea34b77a86a2007be8da23c565dd40079a751006a0aad6006b35e989f085bf9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115351,0x8bad8e5f96803b30085d4576699f81af0089cf2fc3e8075dc0083e4c64c6c7b84d0087acdeab1833cbe008189c60b554c6200085417da9064b494007dbe1b8e0793c59008124a607c137570007704fa1ccb7cef4006fff6332aa0ba6b006314744cf4cca6e⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116332,0x7d516571df208e7007d639a44a6889b5007d6de93dd0ef344007908a3af9696e17007954a30a5c8ac8500797a0d46bc6f1d8006d479b4e68d5e7500718b9ed95e0569800730e8f6bc72ff5a0087b3055b6bc63b50081d891a19a13dae0085ce90a755f27bc007fe00acbdb11cdf00839e6f2ccb2dda1007d74ef626448caf0081218ad73b9ed4d007991b05822def1d007bae9f5be18797100733991ceebf0c9d006723da831fd439c00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118032,0x793e54f41345d1700794e0c6453f1eb5000000000000000000073f0e9c67fd25110075419f0c24ab815000000000000000000067ed88d247a21cb006d97f395ca15dc80083a5f5a595b051a007dc7875d5e743f50081b9b0148640027007bc6c1847053aa5007f84920aafa6e5000795877f3108079a007d0e2b0ae4b4b5000756eb7e2ac73fe20077b8e2a58ea7c5f006f4372d4676bc840000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119118,0x7531042ed5ff08c0000000000000000000000000000000000007106a4ce68c84b800000000000000000000000000000000000063fcead52a3f2c1007f8d33ff9e06fa10079ab1b3158b2e44007d9c2734e0bbca20077a6a09cd6f5e87007b67c1bf2deec3d00753cec298ae81f00077f44f15cf4bb96007148c47076c44600073a7935ade1cc710069e7b2582c828660000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119888,0x7b6f55cfc50adba007589e24751acf9500797a3ca9b0da3220073823990632186f007745bc4f23b8b4700711b4a751f55afc0073b6ce5a9b6967d006d067890bddb06f006f51843e0115fd70061303311581b4170000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1297416354027451923075853602364253235979525242881167998892988

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
