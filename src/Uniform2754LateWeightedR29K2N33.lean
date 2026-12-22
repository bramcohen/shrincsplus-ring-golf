import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,33,29⟩
def factors := Factors.ofNum 5314 9934 5998

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d537fe28a024ce1000000000000000000000000000000000000d737fe28a024ce1000000000000000000000000000000000000d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨543,65538,0xd759dd01f5f79b600d731dcc7e6a4d8800d7cd98c9f332cfd00d7984c716922d6700d933752c893546b00d90e8e1617e30af00d9979bff5a38ffe00d9610b1cf7c2e5500db06967885cda5100d9a2e2f4429759500d9f93b3fbe4560a00d1deaba7eca8612⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨387,65538,0xd94bc32bd3c63d000d94e27e6353185700d94fba524e3c12900d9109bb129e0ac200d91d16bbee9d40a00d9243339b9a290500d3127d16c36a65600d57827cc466f19900d5f9d3232953ea700dd53b5caa859c6700d93809caf63e99e00dd6f6ad4d748c7300d94f1046063085d00dd7c4234aa0e73e00d950cc7d355173500dd6909ac4eb3b6000d928b671ac7b0e500dd0ac5ae5581ecd00d724977b0cf989f00d5ea8e29db570a400cd3862b544c66a700d94ceae0f31285d00d94f4f9b547dce300d950e2076d885b400d911b8d766ff01e00d91e33e22bbb96500d925505ff6c0e6100d31940902d04d4000d57b8988fb3c50e00d5fd34dfde2121c00dbc6f0856852a5a00d939053b7db760f00dbecc790cb63ce800d950276f8fddd5000dbfee904647e87a00d951f432549dbc000dbe68235f61191400d929d397e99964200db676a2b182320200d7264859676025900d538af3bf101f9d00cd3fd31e4ad29a8⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨330,69740,0xd79dbb1fcb5b70500d7a206031d787a80000000000000000000d5eaf104d08103f00d7048fa1e1ee8e70000000000000000000cfac7d4b44a596200d1e10a0de4fc38300dd527c2c51e6d0600d9277fa82dc57aa00dd34cfea381308800d909029c39585f200dd03eb536f91de500d7a4f7ced76032800db7dd4407b56a7100d70e5d941a889e700d991280217cfb8000d35d2019e43648500d1a310a8fcdcfac00c93916d71d558be0000000000000000000d7a0bebafdf7c5e00d7a50d099aafd420000000000000000000d5eecafef970cd100d706880d1d494b40000000000000000000cfb161d2311ba3f00d1e486fac3c1b5300dbc9f83ec7226e300d9297b2cb26081500dba336b1496f7aa00d90ad824c6daf5600db6201016c350ea00d7a80129a91eb8400db054998e5b006b00d7105d402aa439400d9135e6e763bc4a00d35f3029d35993d00d11878566f773de00c9272a6176b9032⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨313,77724,0xd56f7157ef616f7000000000000000000000000000000000000d370048b1dde6b5000000000000000000000000000000000000cd660e5896596a100db9c0629bdb112700d75a021798aee8300db4ead367201be700d71255919ce116000d9ea981cb5808dc00d5738df20a1443000d931f63badc7f7600d38756f8aee6a0e00d702baed621c64000cf5dbb076eab7a200cdc9e3870d48b7500c526331fe2b42b1000000000000000000000000000000000000d572fcbf862e38e000000000000000000000000000000000000d3730c4f974c7fe000000000000000000000000000000000000cd64031b94ccc6900db18cee17dd0a8200d75d77fc4e498cb00d9ca3a021fdb04200d7150f5cdb637ea00d951218846f8dd400d577201b84b13e300d7a70b4f40ebd1900d38a80067442bb500d567ce1d5251b0000cf5d86df448f18900cd38655508439f600c5170432b4a6669⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨491,83755,0xd7fb252740953b600d5314c469fe06d400d77e5429bb5efea00d3bc23b50bedfca00d5fe0314b223bc200d30b147609903a700d51adc3194fd5c100cfda0f136ae19f500d18e17bb8c63a0100cb120fcda0b565e00c9299026a52335300bfafe9fe64d764a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨547,88672,0xcf320bf2eeae68600cf3b7f617d7bea900cf41b464fbf206600cb7f619b69a8bda00cbc26a88dabbce100cbe89c98d241cb840c349cadfbfcf24700c5d20852d60a72d00c73ddaa02d4d3dd00d7146d15c455e8a00d1b8eb892e2d51d00d584ffacac33b7100d12b3f789e23e2900d3dacca89b9e36500cf45eefa9451dd100d1d1c856c68e0c600cd006cb3cda35bc00cf0b17e3172ffd600c771c681a05f9f700c555622031903c200bbeb880a84beb4a00cf34a27efacb1b100cf3e15ed89989d300cf444af1080eb9100cb843db1f0d9dfa00cbc7469f61ecf0000cbed78af5972ed840c366105f306cac600c5db3a57f47dac700c74273a2bc86dab00d70c892761e580300d1bbf3d4390aa4600d57c3fa6faa501300d12d5fb99771f3400d3d2a396773379a00cf488586a06e8fb00d1cec1a2e0479f600cd02dabf113becc00cf107a15ad1487d00c7765f842f993c500c55564748d7fc8d00bd00e2dad581f61⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨616,92342,0xcb6225418b94f5700cb6cd408608fe0b0000000000000000000c7c012392b25ecf00c905c31db2af9790000000000000000000bfe7d913d5b08c100c320db428a1e84900d3606e42c9a65d000cf147b9173dfa0400d1dbe818f58aadf00cd675832110811a00d115e39993b205700cb7443bca3ac9fd00cf0953007fdc7b800c91eee3378a470d00cb451138fccd4ee00c3ac80a9c73324f00c18b3c10884ae6100b919750f228079e0000000000000000000cb686be7e6f5b9500cb732a01000cd0e0000000000000000000c7cb14a613ae42b00c90b7632c2cfb3b0000000000000000000c10deb36bde94a500c32c9147235b08300d3575ac55401dab00cf1886422f8f12f00d1d2a65a262f7a900cd6cdb5d9095a9b00d111cbfcf01520000cb7aa42579d7a8600cf07ae5d3dfd0c500c924c0edc4340d800cb4805c446c614300c3b9148edf5bc9800c18dfb13ab0b88000b9261d0ffc3fd9c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨654,94236,0xc79a654d8c011ca000000000000000000000000000000000000c5161fc1c48082b000000000000000000000000000000000000bd8378ace89281600cfa05260137d69900cb43de54474b60a00cf13c3d9775100800c99d003b5b61b5100cd3c72803ee2f5300c7a43807dfc957f00cb2b3908e12540c00c53c9b72f1cd2a000c76f6e7da62baf400bf9507a00c412b400bdb7d6c40db50e200b50a86701d245d9000000000000000000000000000000000000c7a5fd30ee5cf49000000000000000000000000000000000000c5206c67c3f7546000000000000000000000000000000000000bdae316f6703eee00cf962fa7428d53700cb4b7c4688bb4f200cf0ec517adca0b200c9a7472df7d0aec00cd380f486cfc17800c7afef515d15df700cb294d2d72de19000c5475397afd47d400c771a32fc9e157b00bfab63aca65ed7400bdbc48ef5eb5d6900b520357d0490eda⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨871,95252,0xcf96702894755a700c7822667b4ad6eb00cf0a1c6722b522e00c5e7808b46eaeee00cd2c5fda2f72e8f00c3e862b19f1fc9500cb138a82843eda600c15cf456cf6c56700c7389991627259e00bb5c0101ab8a15700bd631082d9c37d000aff5676ba9496be⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1238,96266,0xbfe08bba357114600bff1d3ede05c41900bffd2d9e50e468500bd0f5cde562315e00bd40b504330476d00bd5cd2a45632f4340b5129af4fcbcdde00b737f2e987ea50800b7a3ad0b8874c9e00c9162619dc3fabf00c3acf40e097678f00c7678635f43866800c309da89dbe521200c58d25e6412980900c102749f5cf815b00c35f5602520d7d200bd6ea9ff3c1772500bf6f5d6c533cc3900b7e59b178411cc500b700a7baea472d800ad6088d793ce1dd00bfe08bba357114600bff1d3ede05c41900bffd2d9e50e468500bd0f5cde562315e00bd40b504330476d00bd5cd2a45632f4340b5129af4fcbcdde00b737f2e987ea50800b7a3ad0b8874c9e00c9162619dc3fabf00c3acf40e097678f00c7678635f43866800c309da89dbe521200c58d25e6412980900c102749f5cf815b00c35f5602520d7d200bd6ea9ff3c1772500bf6f5d6c533cc3900b7e59b178411cc500b700a7baea472d800ad6088d793ce1dd⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨524,97091,0xbd03b5c4958084c00bd0c901218166280000000000000000000b9343be2864b73000b96ae7d44f8245c0000000000000000000b172c05a58fad5700b385d71b00cd44e00c52b746b1dcf2da00bfcc1c3753a829b00c3802670bcaa6df00bf1b31b96a378e000c1a717c5f35de3000bd12bd226acfc7d00bf7d598ee1b473700b98f681aa7224fc00bbba60bb653b4da00b51d187eba8f24700b31e55950a41c1300a98853f26ab8bd70000000000000000000bd03b5c4958084c00bd0c901218166280000000000000000000b9343be2864b73000b96ae7d44f8245c0000000000000000000b172c05a58fad5700b385d71b00cd44e00c52b746b1dcf2da00bfcc1c3753a829b00c3802670bcaa6df00bf1b31b96a378e000c1a717c5f35de3000bd12bd226acfc7d00bf7d598ee1b473700b98f681aa7224fc00bbba60bb653b4da00b51d187eba8f24700b31e55950a41c1300a98853f26ab8bd7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨562,97086,0xb921faa1afc9db1000000000000000000000000000000000000b57a595b6dc21c1000000000000000000000000000000000000af1a7ac303c61ce00c1404b05d8d385000bbec22506e489a600bf9ba88637ee2ce00bb2fef66d3e782c00bdc880f2869042700b929966138e0a6600bba1b1eb191225000b5b14807857923800b7f24cf81d966ed00b1120efdabc8b7800af3aba54643c52c00a580c54ebf8db54000000000000000000000000000000000000b921faa1afc9db1000000000000000000000000000000000000b57a595b6dc21c1000000000000000000000000000000000000af1a7ac303c61ce00c1404b05d8d385000bbec22506e489a600bf9ba88637ee2ce00bb2fef66d3e782c00bdc880f2869042700b929966138e0a6600bba1b1eb191225000b5b14807857923800b7f24cf81d966ed00b1120efdabc8b7800af3aba54643c52c00a580c54ebf8db54⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨751,96923,0xbd5893db9532ff900b908e9ac386f42000bbbb618ed222fe500b747793f3b89fef00b9eadb7bb6dbc4200b53ed4e632763ee00b7ba7f690e517fe00b1b8a0141f0ce0400b3f20b0e67c7fce00ababbef01df71d100ab24861196f95d500a12f178ccbd9a13⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨400,118192,0xb32da83b5688d9e00b339f9b3095cf9f00b34210ce81b27cc00af0c86cbce69c0100af40f6760edfbf500af5ed715165034c40a55926548df620900a7d7ccc14d31cfa00a941cb014621e4900bd67f74e78bfee300b7a57c22bc9d3a400bb7ab6c8cfef99c00b5a780b4721da0800b950b051f5c47ae00b34793d6946b44700b5ddb0ecebffa7700af71cc9f84f631100b18b12cdadeac5800a9765c3a5c28a5f00a76ef82edb46cec009d77dc8805adaf8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨302,115498,0xaf2df04b2eeb7d300af399d1c63b500b0000000000000000000ab1fafb99c46c5000ab5831761c129900000000000000000000a1f253909eaecdc00a520958fdfa0b9400b94e746a889022700b387ded4319e9b400b767f77af2d58c400b1933fbe2e7910b00b5494b6cf31a65800af41c62f2f66cb000b1ea0a1b5ca812900ab7df8db703356a00adcb971590ba41500a5adf6f1dcfd19800a3a5182a8737ae80099ae65f455e9cd0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨326,113924,0xab3eb2d712fbc42000000000000000000000000000000000000a7535eeef9916ff0000000000000000000000000000000000009f7cc58f24def1300b5470a3a10fd31b00af7eb51d555e48f00b3656c7c7fbece700ad90c9b801958f400b14e36c294efd4b00ab4817ebbf45aa500af000bcf26370c300a78a934a525f0ed00a9f6ac5c921385100a18ee933238bb33009fcf23f8e88eda1009590bec63980937⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨356,113133,0xb14ca812c57f5ca00ab836cf225d3ae400af6df1e1c116b4a00a9987485c960f6b00ad57e6a5bdd11d000a74f0f0ed4e05fd00ab053020aeef42f00a37f47ed1a09e5900a5e6c8d59ebaa9f009d1df50f13e908a009bb3d61f42844fb00912b058f2e91b89⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨320,113726,0xa3339c79b1a035f00a33f77b76eb300b00a347412d15ec46c009f171df77706845009f4d50bbe6641e1009f6c326319fdb37409560f046b27c6ab0097e70829054e16000994c0939773651700ad585d0a6e89bb700a78cca33eef3c2500ab778c0a3028f8700a59d80b8dac288d00a95a64d80f6361c00a34c8f4e8908a7900a5f96ce5f88a03c009f7fcb07f6b6f6200a1a502f7eb5583b00998236088e4add600977f7239b41316f008d85e10e5766be0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨269,114489,0x9f3bced3fc682d4009f4771ca8f7f3c600000000000000000009b2d090bd2028a8009b67910eb5c802500000000000000000009304ea09b1377ff00952bd27873040e500a95f7d0088a8c0000a390c445ba7b81f00a77d5cafab6326f00a1a005ca1842c4d00a5601c983e7de20009f4f922bd44099700a30715459f99cfc009b8eb1dd3ee7b3f009deb7801e3404c30095bd9a2cc26b7a30093c6ede830c766c0089c3c448c3ead30⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨294,114498,0x9b51a7507c71873000000000000000000000000000000000000976519a0a4a52740000000000000000000000000000000000008f918b05a97e17600a56890b040f72ba009f9876def5ecfdc00a387fd19a19aec6009da9ab4b38091b700a16cdd983568b68009b5b406b3ab1b8c009f15971e2e6a85700979e6fedf32cc7f009b0e0bc353afb8c0091a074596e308f7008ff7dd06ca80c400085a7afabd167238⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114456,0xa177c4ff297c9aa009ba6c5e06410197009f98967d61ce59c0099b8ad83b5ee91f009d7bc8194bf7392009765e6f44d51b1d009b1d26ff5867d8400939555f9309406d009707060006c3b64008d2ea6ad1d40fa5008bc9ebbf4c209a10081312cc0ef6415f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115102,0x934f001832dde2b00935b2006c8c6dad009363376f45a6595008f34ec33ea7cc79008f6c34a990d6328008f8b755718d5ab10085a6f63d4e686480089181da7a3fd1d400896f7b1f29bb2f4009d85ffbc529ed980097b5c15577310dd009ba453aff1618710095c2eed6a915968009980132dd70da89009368932f9ea21d9009716071ddd49bbf008f9f196094907ee0091d10770085b6fd0089a6e450f9bdb2000878de833ea3736b007da9a62e3a2105e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115447,0x8f5b6d4007d332d008f679d02a08659c00000000000000000008b52b53f3f6b38d008b8ff08119498ab000000000000000000083312a01e520283008561d9f35881aff00998a9e2c551bc0a0093ba5eb14035b100097a8e91650c796b0091c7fcc016c548a009586b8207cd54f5008f7001ce57f3a7a0093239e4b8a6bcc4008bb83092ef72311008f136d40ab0ca1c0085fa1cd1c4f23300083ed51bbc6d6d2e007b003709e5567a8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114875,0x8b6f696bc0ca6fa00000000000000000000000000000000000087882d9862d2cde0000000000000000000000000000000000007f82da195d5ad1a00958c3d3a349393b008fbc71b20e4f37d0093ad18ed595201d008dcd9e08ce83aa200918f0d50d36afbe008b7974dbc13a28b008f2ffc28d10af0b0087c5125d505d87b008b296eb7b9f53140081c6f8189314c61007f60fcf3d88a4c9006fd99e38324bbbe⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114459,0x918beda0dcdb753008bbc3dcc9e826b1008fadc19a2aebb930089ce488957df0ff008d8f077c2a6f0a900877721551435db6008b2a814ccbca2700083a3ef90247fe4100870ca0992393927007bcf7f75f59655c00757cdedeec1d344006783690a17ffce4⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115360,0x833a9376a3da06700834beb9e28cfa89008355bda5ca66af6007de7bb090729656007f3b677ba091aeb007f5e9fca99910c8007321e5bc00801e900775f0eee51c1f2f0077e0435814cef99008d8839b45dfd64c0087b6977e588ec7b008ba42600cd9eed10085c048f3060847e008979dcf4be4946400835c6ea8126a709008707b6785c20684007f74dfdc59d0762008182012b6607d5b00791652f425d064f006b8c00c6777049200000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116948,0x7f23e9fabcfcf59007f32b52ed7185d4000000000000000000079c0f86c23e9254007b24eb2cf3efcff00000000000000000006db4b9dcb5dd57b00736a0018a7b463100897515deb8bb61f00839ebbbaf0e8812008789ccee3aac2410081a10b70f8ba44200855c3643365e9ee007f3c834670e34580081e4844a65ace59007b4f17bbbdda70d007d866bada5ac87200751f125d1751db90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117953,0x7b13907ddbc37b800000000000000000000000000000000000075d4d2c0ba15bbf00000000000000000000000000000000000069c2569661d65f60085591e54aee7887007f7e385d621b491008369556f5ac4ac2007d7d3887da49d0900813d3fb2bee146c007b1ea25477b8e4a007db9fe1ee0f57f9007727d77957ba163007973bef3ea71e42006fb0c35d164d98c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118662,0x813a11a4ddcbbcc007b5aec8e605c0b1007f467ae4cb250ef00795719a0f2c760d007d1b10da1e299e90075f932a24760de700797eb2aac7418a90071d1b855ffa8a12007526919b3f12b1a00670d2f3bfaa00b80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 7631402546499526388899353043085206216450193828505072402250328

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
