import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,56,30⟩
def factors := Factors.ofNum 4291 5303 4473

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34d1917bca7bb900d34d1917bca7bb90000000000000000000d54d1917bca7bb900d54d1917bca7bb90000000000000000000d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨62,65538,0xd5ce330ace600fe000000000000000000000000000000000000d72ce8a46f243fc000000000000000000000000000000000000d75e16189b6fa4300d90cda185c2a87500d505458262b6d4500d966d7fcf8bb8cb00d55cdd97b0cb2ed00d9de63fe2a7a28300d5ceb4c0ab9633000db3ded2830ddb7e00d72e8b7c04c213e00db9e3feff8c70d500d76a3619c78934500dbb660f5c00e91800d1a9eb93aa25114000000000000000000000000000000000000d72718b2a1f9085000000000000000000000000000000000000d780017ad108943000000000000000000000000000000000000d7bdade03638a1000d57bc0d545651e500d54dd210b5d956100d5fad29320a4f2a00d5bda1428a75d0c00d751b0115b4bf0000d7276caa1443ebe00d7c03b13db80b4000d7821fbecdcd1a700d9221037c56ca9900d7cd608fbac0f9900d91eddc5683132100d1d537a31ec09c0⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨169,65538,0xd7a20aececbe3bd00d759374dc226bda00d7c6652a81aee8600d77434cd084ec6500d7da70978e7c4cd00d77958eb10bbb2500d7cae42963271ce00d75349e6facd4e900d76338c56a3da0000d56b1892cbebb2b00d33e8de7c276ba000cf3c52759e48d32⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69179,0xd5e4f9b8043f40100d5eba6e1b44d05800d5f009693277aea00d52127d2dd2fd1b00d53924f27ff9b5300d546d01360efab900cf3880e3c62912800d16b57c4fe32c8000d1dbbde595cbcd200db840fb7d3253d100d7535666446224f00db6589d35da7b6e00d733c5a2586414500db31c18c6ccd12900d5f3062ebed10d100d9ce57ea2826d3000d54f7c7f43c988300d9065725f0b591200d31043f37b8ec3d00d331f32d3f66ee800c93a5d4123e059400d5e25235a7bf47b00d5e8ff5f57cd0d300d5ed61e6d5f7b6400d51f298dbf9211000d53726ad625bf4900d544d1ce4351eb000cf2f72bd680860300d166d0b1cf226ef00d1d736d266bb74000d91820833585d6b00d751a8cba381b4700d902e1e3e63b87100d7323901f68bfae00d7bc0e0549659bb00d5f05eac625114c00d7511b370a46cb800d54d7e3a262bc7900d57f3825518ec0000d30e0069e40697200cf9d209e53a964a00c9286b36f1b663a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨591,76526,0xd3d4d0212cbcffb00d3dbb1aa65b68a00000000000000000000d1e4cabf1970b9a00d305fcee723be790000000000000000000cbbe392dad2602300cdd1db7ee5c80ef00d9f1acb0610281000d5a3e3105f5871a00d99c370b675d54900d55483317c2993900d937cbdb76ab45000d3e07019ad1d14d00d79ab3201e1a84800d312dc2812cddb100d58628a2c219d0300cf4a957d3fadaaf00cda691bf497a4ac00c56eaca459bbb1f0000000000000000000d3ceeee629368dd00d3d5c8940aeca8c0000000000000000000d1dca18d650d28900d301d3e14b6394c0000000000000000000cb9dee4d95f7c3700cdc0510b118b56000d769ba9ea74866200d59f775dcd7f7e000d72cca83918a9cf00d550bf1488c2eff00d5c86796429d3af00d3da81a9022e20700d52df516b21208b00d30ea620276417a00d31fcad7b35c31300cf416303d8141da00cb2cda8ead1a93800c52d7d4b069c118⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨480,81806,0xd17cf53ae9334a6000000000000000000000000000000000000cf66b6e27b9a892000000000000000000000000000000000000c96fd4d21725d5b00d7e7d90d2f970f100d3918985dd7150200d778a9363f5af3200d32e378a981c49200d7059d30229a6d800d1820487330a42100d53602c9a5ec8f600cf811ca857190a500d1f77cb8f4c64d700cb55e319b9a0a6600c9f468ab194a8dd00c16249171262ec8000000000000000000000000000000000000d1742fb5db0a154000000000000000000000000000000000000cf5b45e86a5df64000000000000000000000000000000000000c9488c1d6c2368700d56436dda3f267900d38a5380c31052300d5144ac10636f7200d32850b06bdc26a00d381216b81b880100d17931972ad2c3300d1caf73d2ffaa7c00cf7567da7fbb95900cf76d957abcb4f000cb3fefbf32d547a00c767c7bcc2dda3700c1217a5a71317d7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨458,86061,0xd3256b87ff7569400d13a1ab826410bb00d1af6cea04b7c3d00cfbc347ddc558c300d11865dd91736ae00cf02a687439006c00cf3035c6086167900cbbcb05a32522fd00cba9dcc5a9a1ce000c701dcb5c16af1d00c38877309fe249300bbc6735cf61994b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨317,89949,0xcb28008958fbfa400cb31279b8edea5900cb372a7841b578c00c7743deed4f00ef00c7b31faa8cecc9800c7d6f3ef5d33c5d6ebf7ebff48f6387700c1d9306ee81290a00c33c6aeb1e83e6c00d314c054d92465a00cdb6bb1ee64a4df00d1800d518177a3a00cd25841e811cdee00cfce3ee16b18a1200cb3b42e2ddd77f800cdc0c7b61343bbb00c7edb053f0f59f800cb0304f28c4281300c36d452042b8c6c00c1953304a74b62100b9411ae0bad784400cb28ba4041262a200cb31e1527708d5700cb37e42f29dfa8b00c77591a8b3235d400c7b473646b2017d00c7d847a93b671406ebf8668ca55296f700c1dbadc805fdb4900c33da997ad7978900d1689312958d75c00cdb7a221d3f767600cff780603f257d600cd26213c54ab94e00cf30a1cccd6a9e600cb3bfc99c601af600cd2af0a1a1b101400c7ef040dcf28edb00c96202b2d93c86700c36e83ccd1ae58c00c111826cb35931900b9446eef18d0a9b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨432,92890,0xc75dca464f86aa000c7682074f43caae0000000000000000000c3c5cb65dcb07f600c506cac72d14ca90000000000000000000bd3b26f8d93d97600bf3e54864f135c400cf5e453905e5e6600cb1205073ad4c0a00cdd6b2f122fdab900c9628e7ab21698c00cd122f878d1c44c00c76f5285f8eb86c00cb06ceb57576abd00c51eb8d1511b06900c7498296cb529f600bfc4fe2c758832200bf11efbb8b6539700b59dc45b68d64af0000000000000000000c75f546d000448a00c769aee711d63280000000000000000000c3c7f7534b1f25900c507ee5c198bf8e0000000000000000000bd3b6d530f9187500bf3f9125c000c2000cdc9669cb20767400cb1329f2485dbb400cd354b23ba0da4d00c9640a92442861700cb6a04cafd3a03c00c770e3e51ea34df00c95de6fe242851b00c51fe50a768de6b00c5bd06444d58a3200bfc676de911ef4b00bd74407e4c6c24a00b593b1e8a4c3b09⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨454,94204,0xc3a38562bb5efaf000000000000000000000000000000000000c127aa91c7ad201000000000000000000000000000000000000bb08b647e4b46cc00cba341422bdb16e00c746148ed45519b00cb164342f1ab55300c5a11cb4aa951ab00c9416ca7831901f00c3ad235a81bb45a00c734ad27da3f94500c14cfaddd40134600c38ae982f9bf12900bbdbcaa6111823800bb4cf0cbbf4e00900b1d3ea2a8ca9e0f000000000000000000000000000000000000c3adaaca9ed6100000000000000000000000000000000000000c1305df70131bd6000000000000000000000000000000000000bb18e08b0653f6000cde10707a3c146900c74d4576dfeea8b00cd3f42fbf6b6cba00c5aa5bf262cebbc00cb70c861d171d9100c3b750acd7c561300c962280b116fa2700c155c62e0ccd85c00c5c5191abdfb31900bbed391773f40bf00bd7dfee64465c6a00b1d081ccf1cb96e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1000,94711,0xcb1a49993d88f6700c38dc8bd0deefb900c974a20e3f7633a00c1fab4e9f4eb93500c7ab0fb665fd24100c1031df51db2a0300c5933603f6c32fe00bd85834369c085d00c1eae34b055042300b7e0f9700386b7a00b99ac3d83e2f22d00af0412120341e27⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨583,100777,0xbd401b2eb402db300bd4aa5f082b8d3f00bd519267ebc0ad900b9780bdbc952c5900b9b47ebce1ae9ee00b9d6f01ce7bb79e6eb1da62e5736703f00b3e8482890a8dc800b542212a95830d100c5ba9887653ae8f00c12d3ad47d962c900c51227086152ad100bf670a8ba754f0d00c325b4f95a528cd00bd5649f9b7be57200c1014ecdcffb83800b9eccb4d8f496ea00bd1d60a7c77ce8d00b571dbf73ff785500b50b49018c26b3500ab7a25293a8a71b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,101910,0xb97dd88421a993e00b98945159288d8b0000000000000000000b5dc266a8acc91a00b7114f94fe040ef0000000000000000000af6863d1b94e22d00b14b4b76bbc2b0900c309f4cda2ab17200bd634d179e28ebf00c146719a02cc9b700bba44ab9a01611900bf5d06bb7e9061300b9913ac51fb304400bd37eb858879e6400b728c7276cc6e2100b979faba7cc522900b1d14f6e51de54100b1552421b2b5c2200a7bf89c4a5b0105⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨363,102059,0xb5d7026744e053d000000000000000000000000000000000000b33ebebbc03b547000000000000000000000000000000000000ad258d52832e1bb00bf3e52fc7d3a99900b9a5e0c4955c74400bd86f22b62668fc00b7f43304904c98800bba46415ebd8ce500b5e1903f18d375500b97c09dc3ce2c4e00b364277bb90946e00b5d2a31287ef15e00adf200b7fefbae000ad8d46f326f68be00a3e13808d436dd1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨448,102239,0xbb82ea221c7965200b5fbf2d9798100200b9da050dc7d6ea000b52c4403b82f21d00b7faf39e4bf2d8400b31e8161688209f00b5c1fa133c89c1100af94508e989ff5e00b3050abb4c2d16700a9d5f0ba870a52600a9ad8e05b1a9af6009fc65221b21825c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨313,103342,0xaf35ec50169f58300af400fb77b5cda700af46b84dc33d55000ab63a08eda4f4d100ab9cccbee008f1b00abbd603ee0a1c056ea3960bc57f6d31300a5bc124fde1e24600a726c5bf0e3fd4700b7d8947ba9263c300b33186016f80f6500b71d8f10752efc900b1636bdb47cf63200b52ac9986ed3a9800af4b41a0a3360be00b1ffa3078baf76200abd20c317ac938d00af14d033273508800a75349b3dae06c500a5e4fe31bf542e8009d3f5b276392272⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨276,104254,0xab7198c05f3fec300ab7ca19b9b12ac70000000000000000000a7c1bf650d4f88e00a90232cc69d5caf0000000000000000000a14a8b142a07ff200a32eefc878fea6400b51963df338c9f400af67c9b5a1b49dc00b351aca0e8b3dea00ada01b6cf0b7a8200b160f55b864c1a400ab8451a136e61b100af342de3616c18200a9186486efc3d8e00ab6bddb2fe8828500a3aadc07321febc00a340551a488662e009993a12a95b93a0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨333,104347,0xa7c78f6fb27f9eb000000000000000000000000000000000000a52d05e444ba0f20000000000000000000000000000000000009f106620c61f26000b15030bfe7b265900abaad95c8f4f06600af93d3ee95b15dd00a9eeefb58abe0f500ada892928c0d07b00a7d1c444194f9b300ab7706708d593ae00a550637127f34a100a7c15b3760fe8d1009fcae0db4e08670009f7f350a317fe420095bca46cdb32e24⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨416,104493,0xad97ec20a87a41e00a900c023cde7a1b00abe8fdd8a0a837100a728fc01aca6f1a00a9ff9c0b6714a4400a51532791a9b86200a7bc36a464f0d4200a17ebe7763a9c1200a3f8a341c6d603d009bb7edd5e81ce71009ba1c8607bf8f740091af05c6e42a9fa⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,105542,0xa12cfc4d350690300a136cb623ecbccd00a13d3c9739acce3009d5414dd41ac29d009d8a3431a5c4ec8009da90ac5912dad66e9587d97a3766abf0097a5f73cbf3727c009917130fdebc1bc00a9f1ed9247cc53300a535038b9eac41f00a926ab21371ee1e00a3601550945819300a72e11b6377742500a141a02f333adde00a3fb5d80a6eb15c009dbc9c6342d22f300a10e93d728ec77e009940bf4019e51ef0097e25b79d72f949008f3424a6b6b1cbe⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,106349,0x9d6934bcb0e4792009d73e883fd1106c000000000000000000099b23dc6aaa68550099f19c088d51c22000000000000000000093435c6ac76c612009523a178afc691600a728dad7537c70000a16cc6745b799a000a55d59fa525b9ce009f9dd0c11b615ab00a3666b2ffcc2925009d7b5d298edc9a700a133aec018a5ea0009b0de6efebc0226009d66c34c8d81dd70095983aa2f22e1350095424713c2ab757008b8a9d923a41047⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨305,106315,0x99c0a0678776ec5000000000000000000000000000000000000972542fbf8e374d000000000000000000000000000000000000910cd548e48ca7a00a363ea35dbeb190009db2c36b149668000a1a3cd4b3a83e80009bef2ae2a936fcd009fb1e254f0d87450099ca9198863b3f2009d7973a98e94e530097470e0aceb06c70099bf7389be077830091bdee62f0a9f56009186741cdb81e600087b96b0f6428214⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106350,0x9fb20274ea01d3d009b071a98c30f89c009dff705c789c53f00992b4970f29122f009d075c5d44c079b0097135319d647ce70099c332675e339e9009378786a51e17e20095fcad431a26b18008db4acf981a476d008daea02b0683f610083922ba4546f3d5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106997,0x9330f5e8cf523d000933a49ae839347200934083292f1a4f7008f5dd908f841aa3008f9131a54d29126008fae3890d55453d00878ebd4aa2a01ba0089c2f6f42d09946008b208251fd5651d009d06ddb1c1c234200973ded46f1359ea009b3314e6811a68b009565abfecf9d59a009937992cc490e08009344a269a6754e2009703e0b6bd94564008fc07689a7d4eda009316bd86fae87a1008b487bc540e00730089c97205333af8b0081270f8007082db⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107237,0x8f63bbebefab6cb008f6e2a61c0dc99f00000000000000000008ba943ad6c01841008be6ef28d2d4e7b000000000000000000083e08c9de1b24ef00871004b4924d83500992e3ee53cbcb1f00936c9e8844866c900976050553cff571009199d1d6b22baca0095669bbcbe66e0e008f755288dc902850093318edf35e52a9008d07aac0409917c008f60ae5062aaa3900878219a7a7e60a500858ff194cc5301f007900a44ba6f58c4⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107011,0x8b99a1c972ad0b3000000000000000000000000000000000000890079827a3064100000000000000000000000000000000000081062bbc1f42f4c009551b586e8f939d008f974617467da1b00938aa64794cb567008dcb527f5dcf1cd00919326a218a5014008ba31812c47d8db008f5825728e74ba400892127d43372f0b008b834e78f24d7260083495adab8ffc08007d80134100914d700714648b7ea24b49⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107308,0x9178452004e2b5b008bc5386ef5be2a8008fb510f6263fa5c0089fad96dad37b5e008db744ef9cb1fd80087c251f5eacf052008b6697e630e415f00851886d2bea7abc00875efd2ef0172b4007d3394a0c0e07e200753a9d4b7bcbfb300000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109200,0x838cb1a63fda2260083a183c658647b00083ad4db58537af7007f42b82507ebd44007fa24c6f46a4cdb007fd15aa1f30edd900737c0f35165fb620077d0c16c51f967600793e1e75d093e14008d95a15811ed7520087e4ffb6ddeb740008bcbbc081bc7a03008706eba8190bf2a0089b81a215f964e20083b556117954a7700874696669f24011007fef14d713edb650081ee30cbef83ed7007970cf02c7bdaa20000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111875,0x7f74f32cc5af2d1007f8734dcc58c1cd00000000000000000007b2647d4a2ad8d5007b8173b15efdf3700000000000000000006f1e46e0058cb0e0073df3dcd3e8f6790089975109742476c0083e203af1d638890087c173e4d261ce00081fb258dcf43d9400859ffe070a217a3007f9350dea540cef00832d54e4052431e007bb9a284ae6cef3007df0d613397a10600757c4dcf3fb19380000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113787,0x7b60423ddf9f8ee00000000000000000000000000000000000077316d3b331a39e0000000000000000000000000000000000006b273322d246e540085839cc278d4674007fc75ae6a4369270083a47aeec10a691007dd69057acede6200817e3f7a0d25d3e007b6e2541bc3239b007f125bde21cbe2e00778303b5c5594cc0079d6f0df45b065600711e76079b1b7630000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115075,0x8164d5512a94568007ba1260326beefb007f7e49a051c44270079a90a6a23e32c3007d552e67132486f007741ca36b92530b0079d925eaf038c9c00732e71ecea156f60075740487b3d93c3006760e78ee5ab4960000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 156890710991476690404186865884104218850897611676975061950349537

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
