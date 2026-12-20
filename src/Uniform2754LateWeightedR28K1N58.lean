import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,58,28⟩
def factors := Factors.ofNum 4285 5267 4462

private def p28 : Recipe := ⟨0,65537,0xcf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨47,65538,0xd7163adff4f046200d716f62fdcd04f200d71771354d7f04b00d754553a15f593e00d75a2e43469d77200d75d8340e0a190600d72a9767d42681100d759c3b368241c900d7735e1fa978b7100d95311c149e591b00d5489b4feccf5d600d9be5814a6b077d00d5b020dfbd4eed400db2337f54e4906700d717c50592947e900db76230acba70fc00d75fa087dba6fda00dbcb9a1ff89f46700d783097c2abc6c000dbb36a09a2f372300d17780123348a1000d7136510a08c1b200d7142060886c24300d7149b65f91ad9b00d7509ea0db7513e00d75677aa0c1cf7200d759cca7a62110500d725d408fb6073000d75500548f5e0e800d76e9ac0d0b2a9000d5dbf8f8f402e3900d54569a42f2533e00d73959fa6e73bc900d5abdad3bc020bc00d798e862d0069f500d714ef363e3053a00d9067b33119472700d75be9eea1267da00d94057b5c988d6100d77e461d51f65df00d91ae2252d54cfa00d1484cc295d6f42⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨74,65538,0xd74db8ddd753ca500d74f66828ebfe510000000000000000000d719692c9c27f5600d721350d09494d50000000000000000000d37d35757da712200d502c180ec6019300db5ea333d0c2c7700d740a607ecb75f200db7614a9433200400d75383137a5343200db7dfe0e38f873200d7508c01e68943000db677a5e127603300d72635475be0ab400db0e038a35214c900d531ca1b3b1c89700d5d6938638cb67400cf1cd1a8c21374e0000000000000000000d7455dfa51d9e4300d747076cd74dfee0000000000000000000d71018fc9ed151b00d717d1cf9c448d70000000000000000000d354c7adf82dcbd00d3db9da4185198d00d7f25e7b2a0f2db00d739f4a2f9812f700d90a428c415fb8200d74bfec13f695b700d9105df47618e5700d7482a10578ac7e00d900fe0bb34311c00d71cc5f2e30b98900d7819883421a3e700d51c647dfc06ac900d3416d18753dfed00cd2da5a91c910e4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨55,70097,0xd5b87f524390694000000000000000000000000000000000000d51e9a3dbfcc1ab000000000000000000000000000000000000d15563e0f628f1800db5fc27de55fd1a00d732d9a026f60bb00db41423b311776e00d713cd5151e2c0b00db10865952060db00d5bb75a632f056600d99a476c6b368a100d5288f32303d04a00d7d35a39f0d0bd600d1c636e92b963ba00d3497c03ac9e28d00c9f6a43f25787a1000000000000000000000000000000000000d59ec660bdaabd9000000000000000000000000000000000000d50579d17e8fe76000000000000000000000000000000000000d1042309c266ef000d7f8ba1db326dd500d7266f506b3492200d7ce65058d5ee7500d7070467becd5a100d78961bb62d723b00d5a1ab05fcdfec300d7294a8b43489ca00d50f2b49bf09a1400d552c76357303bd00d17052ac957a01400cfc61a04a432c4100c923f8b68492605⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨187,77584,0xd74065c87c14e6d00d55a6dc637e43ed00d7096f60c86fd9800d513c897a41124a00d591696f6e1ac4300d379420ba93aefe00d5091bca8cf84c200d196efa84f15d0500d1fb8f1641fedff00cd91a13d5e50d3400cbcc1026dca766300c5207b7883ca476⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨358,83208,0xd10e71ccebbdd9300d1151e8f023ca4100d11980d275cd6ea00cdaebffe08b242b00cde84b13e2dc0d200cf048a53173514900c71486784c7782f00c96e93be98b94eb00c9eae78c942fa7c00d7813889c29613100d33ae5aefdd969500d7231ca66350bca00d1ce9bb2fbf664a00d587d6a1357cc4e00d11c7d69a6f9af500d3bad74fb87178700cf0ef1744d9579e00d14ec217abb8d1100cb1b7f3719121a700c97c00b4fe280be00c12c2c32fc88a7700d10cd2db95f61cb00d1137f9dac74e7a00d117e1e12005b2200cdab34caff3452500cde4bfe0d95e1cc00cf02c4b992761c500c709208d688071300c969a1e504d11f800c9e5f5b3004778900d517b791d9f37f900d33944dea0ed05500d3a8e84fdf31c9d00d1cc2d5e605cf5000d31f26914e25dfb00d11ade785131f2e00d146ee59d824b3f00cf0d2bdac8d681b00cdf452db022e30200cb19064a4f1e02d00c70c378f0c4b05b00c1220a7911f8240⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨415,87092,0xcd7af6faccd8b0400cd83c3e0d88f0a50000000000000000000cb2bf67f6a0c78600cb506c25c00ef290000000000000000000c3d05a76fb478c300c5e810e1ec3a02400d52ca38d2a0eb0900cfe2d9ae017642b00d3b2081d13c7f8900cf522bddd604d0e00d31630326ae14b000cd89df615759c9f00d12e6d25b5e6fd700cb689ce2327dc4b00cdc8622e839884100c75cb8eb6053e3800c5bbc854bb22b9200bd6f7fab70dfb090000000000000000000cd75cecbb75dfd700cd7e92194f1b2f60000000000000000000cb2627e1756536100cb4a792a46d84290000000000000000000c3a9b88a7ca17c200c5d4f6b81713da600d1b5fe5d4cc77d800cfdd88f589da38200d13dd55d2e2266700cf4e3d1d3903eb000cf98e8e427a889200cd84a7103d42b0200cdbf3eaaa481e3d00cb6292d33cd0c7d00cb541020527038a00c752b48694a5f0d00c34c19e352d4ac200bd3a915e2b6ddb3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,89300,0xcb0188f8b2c2e58000000000000000000000000000000000000c7a006afb6c4e7a000000000000000000000000000000000000c18d77a17d4202700d1abb38bb82aae300cd5420e35dfcde000d12d48d00e18ff100cbd088980281fb100cf77df2e0498a7100cb0644acc62e97000cd8c63e6a2e631900c7c9765a504b4e600cb1c92ef48fef8800c36cf96ade1db4100c30c678a064857d00b97ebb9b6405ec8000000000000000000000000000000000000c9f6a0ffa10081f000000000000000000000000000000000000c791db77382b5bb000000000000000000000000000000000000c1620668b8be03200cf3816f4e26d36200cd4dcbb7bdfcf9a00cdba0bcc597b29d00cbc71d4eeb74b4c00cd14b7a2388841b00c9ffffcb58db0a900cb2597043f7f85b00c7bae56501fa54800c7a8daf2205f74800c3558da2bc268c200bf8967522e81ab500b9391510589d4e1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨457,90980,0xcba477cb9d24e5c00c9b9333a917afa400cb240688d550c1e00c925abf9a41c8dc00c96376c66cab2cb00c73d45b77914b7200c7684c717f86b8e00c3f6be7b7a048a300c3da5c84a63d2dd00bf1a921bb775a9700bbb683777ed7d6800b3fbb35deb179bd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,93016,0xc357e065389dc0b00c3631a8302fff2000c36a7a263145fb900bfa2ac1b2cb9d6400bfe9c36fdd3d04600c10922956cb9f1372b7b90cfb78be76800bb07053b096ff8e00bb5e7e011762f7100cb61d75bcef9a4200c714a6ea3462e3700c9da87bf1e7a32c00c5650f62cf3912a00c912c903215213c00c36f802f15ad46000c70111820885bd100c115fcb69628cde00c32140e89718f1a00bb9406916f363a200b9d26dcbde584ed00b1734097698254300c35e5ce20b50a2400c36996ffd5b2d3900c370f6a303f8dd100bfae152cbfd507e00bff52c81705836100c10ed71e364789f72b7f9ae5f4890d5000bb1177470d3204900bb68f00d1b2502b00cd71a66af908eb900c71901e9f4e018f00cbefbb2fb866c8300c56ac4f910f560e00cb1f0fde351f2e700c375fcabe86027800c90c8dba47c736a00c11bb13f5fb666b00c52e2d3efb591ef00bb9e789d72f845c00bbe74493aa1760b00b18fdbc783d631c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94659,0xbf8eafe123204ec00bf9aec10b6631c70000000000000000000bbfd95a57cfd97c00bd274952fbc51850000000000000000000b569b23e50ad10900b7665e22787352d00c7a40d00fc0208100c3460d2be443e7000c714fcf7c7e3f1f00c19dba752522c7700c53c3f8ec3d850b00bfa37222eab60c800c329ccc053f7f3800bd424906139684d00bf70e1a0776d78700b7faa44bd4b4da000b737b55d2afbd1e00add5ebf2e3318300000000000000000000bf9f12bc5a8fec100bfab7551fbee34c0000000000000000000bd0dd51c7ab4ae300bd36c8b434101430000000000000000000b5bb2164d3db43200b78af8aa17844bd00c9b6d155b7445f700c350e47ba69769a00c9215d0519e231200c1ac2effa4db0af00c74a60a5b4b84ab00bfb4158d56d5ef600c5371ad62bb857700bd5212b4aa0422c00c1815cb512c36c800b9109b7432f69cf00b945a287849771f00af25a79bfd0855a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨711,95140,0xbbdaff3d359cf52000000000000000000000000000000000000b94cede5d758b45000000000000000000000000000000000000b3311a1f265aa5100c3e698312d3f2e300bf78e6780a32dbc00c33fdd5c06a3fa200bddd656ffb6928f00c16ddb320b8539700bbe6237b5e733de00bf5ca1d8d5f871300b976f6d0d3a7d6600bbbc8f8c4cc1a6a00b50dbe0bbeac0b200b37a468e8c95d5600a9f9b48d9a7c0b6000000000000000000000000000000000000bbfb9f0ecce24ea000000000000000000000000000000000000b96c6ae8acaeb1b000000000000000000000000000000000000b38168b7370511f00c5fc559ddfb4b0e00bf8d7ca337e1e6a00c54e27cfd32fed700bdf962d25476de500c37e33ad17e8fd000bd038a5261c020200c16c3553f607bab00b9978bc5000f94300bdd06c36216f8d700b53769bf8e6575a00b58b2d158afdc7200ab54fd5a8cbdad9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨815,95156,0xc325e08ad5576ba00bbd7729ef049b3d00c18240e59ece12f00bb2c85a7245731000bfb8f1a204a2cb900b9350f268d411b800bd9f8c0fc36676000b5d99d60acd3e9500b9fb6a7668c4e2b00b13f2b927c836f400b1a69832fcfb2f700a75e738e4d034ec⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨466,100500,0xb58636cdb055d7d00b592bc3c0755b0a00b59af5784b0353500b1d9f18ba3123a500b3119e8e9ed60f800b326802b7bde48d72ab39543242d139000ad40f67ef5ab59500ada852beb808cf200bf08f9d5624db9300b967fa62b0cd93600bd49a66c5c4552200b7af75a4f0f009f00bb6440d15c30d5e00b5a08fc0af83ac400b93d7a4b4e748d700b333c04dd47aa5b00b56e9234b7bc0eb00ade794a33c40bd600ad679e366a59ef600a3fb30fde60c0df⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨308,101303,0xb1dd72b3c251a5f00b1eb3f99211513a0000000000000000000af3349c195bc10000af5ebba2a6449100000000000000000000a7df2cb8fc2714e00a9b68e870809d9c00bb4344a67b8201f00b5b0d15f5a2af1600b98fc24b9f97d5a00b502429d10203a700b7b07e2be95165500b1f4dc3813c0a4900b589898032043bc00af7ba502979586800b1eb1bd79badbd200ab33d710a77082800a9ca8df3b6455b100a134f2fe23d705f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨363,101339,0xaf2d1301e8f6def000000000000000000000000000000000000aba156cd80c66eb000000000000000000000000000000000000a58b6b8b3c2e8d000b78bfd12962761d00b30717357a2c2ec00b5ea56753e3801b00b13ada8d79e14c900b50ab34696f347200af33938cc28ab7700b1e9938d7b5896800abd029b9efe021300af32cf76cb976c600a74c89daaf7358900a70fe7a0416bee0009d500cde96e0678⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨441,101575,0xb3eca4b4e62ebb500af44272802ac1c800b32ffddee8caf0200ad825ce3df6ddab00b1484bc6b3f552400ab75274a9d3a4b900af26f6f31f8f83200a90bd1ab698f39c00ab5bd3e71384b0200a33fe809b12118000a32d00db4498243009945893294b1947⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,102773,0xa79b60f7d58a7cd00a7a8954d68070ed00a7b14168c33e4d200a3e028b4131bc1900a515f365da344bb00a52b8780bd79d3a729d20f3e9d5d3375009f33e8ba11978e0009f96f039ab1b7aa00b13332d6e8bbc5400ab8e155600088db00af75938d70ca42100a9d252660e6ebbc00ad8a307bed4327100a7b729f402920dc00ab553a5f440969e00a53938e6e02936700a777d7dd95e83fb009fd38b8da5199b5009f5d8a28e62a4840095d8eaed1e9ae8a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨268,103748,0xa3f27ab33a9cb3700a50083cea3f374f0000000000000000000a134b99d078d39800a1613c3e5f95ff3000000000000000000099dc18e4be5fb23009baba978cb2a84c00ad7458308a1e78f00a7dd2cf7f3a6f1300abc14ffc511dd9f00a715a5df6912c6400a9d93bb39be588d00a50594fe1b642ec00a7a1674ca44282200a17ede2d554e66a00a3f515a03e1e946009d2ab812619bcf0009bd5a358dec64a100932f890fcbe96d3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨333,103866,0xa137efc8fadb9f70000000000000000000000000000000000009da349c10153ab2000000000000000000000000000000000000978dbdb1aee46e900a9c41ecedefacdc00a51fb339a8e126600a910fcddbbd01a100a34f93cd088749900a721219ae1108b800a13ec0e0e834fd500a501f5c659f230a009dd2f3367c87be100a13a3e65bb2f9be009948469c37ede9f00991ad7ad01b6080008f524a61f8f0521⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104016,0xa716a55f6fd798b00a15f9500370ce0000a54fccb873e9e0c009f991b34838d7ee00a361f8d678e591f009d81894f46130fb00a136a41a2163bc4009b0e8ad42341f0d009d679de86e23ddb00954409e4f54df3e00953cd5d127ae51c008b35a8375e2919f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104710,0x99ae06bf2b463180099bb16569abd9850099c3cdaee65a0af0095fa623ac7e9e3300972217348d0a60b009736f3468236b92008f2ab0c9213d50e0091500b16906951f0091ad95109ae3ea200a3543ebb562f278009dac269d63a962400a19641ef9d80b88009bec731f7754559009fa5b39d6c5d5880099c9935984e71df009d682f53c5c4bdd0097440f3ff82ec9d00998cd0a7db547140091e8e8b0c783dd60091525c53d382d3d0087c794ee5a7d10e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104977,0x95f858d35c6980400970382b161d5ab300000000000000000009335563a6ddb917009361ca56a7e484f00000000000000000008b69cabf514c581008d96b4890d0c0a6009f89b95e909e00a0099ee1fb4a216322009dd4eec9d022abb00991bcd680531630009be813bfc143fa30097088b243b514bd0099a9a9f06b0f48700937ee87ed1beff40095f7f566c5c7c0d008f202284390c8a2008d297e50ea4d607007f9442598ec2cd0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104779,0x932392307d0abb10000000000000000000000000000000000008f7636ccdd5020b000000000000000000000000000000000000878b9f3602f1175009bba2c39fd5741a0097155b65877cd19009b07ebf064c094d00953f99c6d6cd5260099139640d9f5d3000932a415eaf0ea160095e14ca3e5ab6c1008fa5767a517fad4009315723fb8a044e0089ed005beb37325008522d08dbbb544e007904591963d2e18⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105096,0x97eedbace1d29ba009335fde625d9f6300972580bc6a8791a009162165363b310700952d64fdef304b6008f4199d3345e88e0091f714effd80681008b9a29f74577cb9008df812eee1d57bb0083d04f0826ba481007be2ff2b7bb529700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106976,0x8b1c36a73641ce7008b2b1537e17c542008b338081ff26f480085d978675e741a60087329c00c72e5110087550280c005e15007b1edc0ff88a232007f5ec945db7b28e007fe0378c6de129100950bb6e5293f4e3008f4ce944cadf188009335c61b6e6a09b008d708f8001e9ff400912ee63b39ee963008b393d140ee05c8008dcb7d64fb6cf8800876abe067a792250089643d318e8f4b80081165e28f0d89750000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109617,0x870be02e8b86e74008718f0070b1322c000000000000000000081b127b7c309c1300831b4c00dde3f57000000000000000000075b0264fa537808007b69b844609b56100910da1ad94ad7f4008b4bd3e9fcea2d3008f2fb14d0ced2710089646c39099011e008d1f0c298a552000087219a132d90bc20089a8fbd48197c9200834469a4d53dff8008566dfd47c04307007d1f0b5020f493f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111499,0x81fb3893b1f032b0000000000000000000000000000000000007dc27f5259ddf1e00000000000000000000000000000000000071bd9e854643c91008d014245c928ecd00873a48d1b22a314008b1cd649615c2ce00854b8aecc9f8c0d0089086a7ae470f09008307908550cc7da008583de50c1e4b76007f1d04f332ca8cb008154b03b6b41bbd0077b06d7e52c06560000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112766,0x87dad3e077b1d500083209e851939a7a0087039745873cd7700812c2fce8311dd20083d91ed5aff06a7007dd0579f262e8dc00814f29afa27b6990079be8e433a9b7b9007d0d6146fe5b5a9006f0a5d204f937a20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1928095177403910206253944558781452926573056425025336358020178443

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
