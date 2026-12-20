import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,65,30⟩
def factors := Factors.ofNum 4268 5156 4429

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d343dd4f202e73b00d343dd4f202e73b0000000000000000000d543dd4f202e73b00d543dd4f202e73b0000000000000000000d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨49,65538,0xd5d3a2e32920051000000000000000000000000000000000000d730ba70a7fef16000000000000000000000000000000000000d763f92b615ba3000d90fefbbb4ca6dd00d50842704dca96900d96af9a8ac1542300d560df2ddc79df800d9e3fe6c930ebea00d5d42499065628300db41db27eba0b6400d7325d483d9cc5800dba447f88d988e700d770192c8d7533200dbc1a4f25f28c0e00d301491f9708019000000000000000000000000000000000000d721a92e1aba18f000000000000000000000000000000000000d779440acb444b8000000000000000000000000000000000000d7b787f3065eb4300d5757684ccaa82400d54790ef25f909900d5f2726ab3a2fee00d5b54dc453eaca900d74c2c9c98ecd5000d721fad1b194cbe00d7b933bb9428abf00d77b5346ab5a37c00d91e29f9dbee4b900d7c6cb3c8021e1e00d91ea63ebb1718a00d3157a83427a775⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨142,65538,0xd79f4d304d4043400d756aea1b60fd7200d7c41c2576eda7000d77224b5f88079200d7d96e38fae929200d778a1398ef5d8300d7ccc152321c1af00d755916aa96615e00d76b524222a8b6600d57ca7d3f64283900d3829d24c98833300cf9daadba34b6aa⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨420,68921,0xd5f384ee785330700d5fa2ed82252aed00d5fe8f3d2d7576c00d5319c3c67a052900d549c29da5fadd500d5578540631770500cf83db5ba03ae7d00d19b08dd105027300d3086f43ad25b3800db889f82747c43b00d757c3eda4b00c400db6b8732b1ec2d400d7398b714b99f5200db395cb6171deff00d700c547377e27b00d9e08ad28e4cb8000d5604096fdc97c500d9194ddd060eb8900d32c7e155c2c6a400d38df27dc91dcdc00c9a0f543721546a00d5f035b8fbad16500d5f6dfa2a5ac94d00d5fb4007b0cf5ca00d52f17a56c49c5500d5473e06aaa450000d55500a967c0e3100cf7807a38d7203300d1951f0106ebb4e00d3057a55a8737a600d9137e3dd00b4a700d755b0efa4dc3a800d7ffa63de0306de00d7379fe823a569500d7ba3c2573e723a00d5fe3b58f25635400d754592ae26469400d55dbc000272ef000d58ec8292c147d300d3298927577a31100d104a84ac07cc9c00c986d6cebd3d88d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨627,76050,0xd3f5186b8ac1de900d3fc2462bc3038c0000000000000000000d30acb163e3456100d31f1942dad27a40000000000000000000cd1b97db92a949000cf11ad8be695f0100db031ee1ccd185e00d5b63fc1f6fcae700d9b08f8e3e2020d00d5667a7ca79431700d94ae3990b3318500d5007fd99e0a6fe00d7bb52cffe2ff9800d32c6d1fb579d6800d5b1fd3e0f2230300cf7ae511d0b081900cf1754d0e3afcd200c5f4251fffb09d30000000000000000000d3ed7be9c73015c00d3f47e153da14820000000000000000000d3056364ccaf5a600d31997babf0963d0000000000000000000cd051e44aa8186200cf05879ac19888300d76e1357e46df6f00d5b0a41cc3825a600d732b43f8573b3d00d561aa84160cd3300d5d690d09d9adab00d3f952b93d89a5600d53c9327bb01af800d326db322bcb4ec00d336ba198b3ab0700cf6e307087f1a1900cb81d724156a39a00c59189d477c6a6f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨492,81224,0xd1a5bde028f9a45000000000000000000000000000000000000cf989395014d8ee000000000000000000000000000000000000c9de419e47bee7a00d9068115584211c00d3b15859cd5d12200d798df95a1a8d4c00d3494e3b330942800d71f754db72990700d1ab16b3d21b99100d55aa7294035c2700cfb4ba3439335a500d32289192f0286300cb9ea81dd08552900cb54ef5f80a923c00c1facb2b20dec89000000000000000000000000000000000000d199eb05ec2f781000000000000000000000000000000000000cf88c40abd55ed6000000000000000000000000000000000000c9a54e8983ef58a00d574871a0035d5200d3a7dfe7658a24600d52369048bb95fa00d34179e538146c000d39b1d38e366c4000d19f328e178934000d1f2746086db1e800cfa491b8591577500cfa3e20a326639200cb7f093840124a800c7dbaea61ee6e9200c1922f13f2d0787⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨422,85437,0xd33d42b3852eaef00d15c4eaa99cd89c00d1d6b62a2444d1b00cff14d1871f0ab200d135fe709fb476e00cf262911224321c00cf5726824b9b9fa00cd042ad8054129a00cbf45e792d7fe3000c750d3a9eea160c00c511bc54aa3dd9400bd590159c4cee04⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨289,89231,0xcb5e918bb539cb300cb68fa4b91ba1b000cb6fd06d29c1d3b00c7ce71671e2b07500c90c02c1e64ff7900c920f909895043580c1136e16d4a4a2100c33ffa25c490f3200c3a83e880d08dd000d33c1831354fb3000cdf6be89bf8392d00d1bae80cb8ee67500cd5415f3de6986000d10e81befca8a4d00cb7478c7732e8d300cf0d1442892c03d00c92e464937b105f00cb48df3467f2f0300c3e80e7e1835aaa00c32ed72eeca346300b9ff7e2c6ddd70100cb5f6f13dcd7cdb00cb69d7d3b9581d900cb70adf5515fd6400c7d0117042cacf700c90cd2c6789fdba00c921c90e1ba027680c118750720e1d6c00c341a317db4613500c3a9e77a23bdfd400d19528c38dccca600cdf7cc4740983f600d11d906a06cbd5100cd54cee03aa51ad00cf5e98be2e42c3100cb75564f9acc8fc00cd603dcee6d6e7200c92f164dca00e9f00c9b82658fb1186f00c3e9b7702eeacad00c1914f47d40042300bb0244f3f692f73⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨399,92007,0xc7b071b4bbd834000c7bc85a31deb83e0000000000000000000c527f707c0b1c5c00c5530b16b418f780000000000000000000bdd98d1d144c4b200bfbf54824649ea400cf9e9c918d530ad00cb45a59df11ac9f00cf19d5172a1c76b00c9ab0911eb13c2d00cd4e38ad82192b300c7c4ecc6d6bc6fe00cb4948d8a91cf1e00c56fba41ea08dc900c7b2955ee45da2c00c138a53a1a8fd5400bfadab361956c1900b75b7ae6ddfb73d0000000000000000000c7b243a95fa164e00c7be5cb73896b5a0000000000000000000c5292eadd19e45800c554536a0dc62ed0000000000000000000bdd5031594df8fa00bfc02e4038aa90c00cf0a4afd070a8ee00cb47036b70dc90b00cd6c3d976ddf2ab00c9accea3649819500cbb1d7dc34f3b9f00c7c6c7586f54f8000c9aebad735aefed00c5710d2a662f01200c71fb92d2062a1c00c1393a26a755c8500bf1ecf7234023ba00b743e031e41dbb8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨467,93170,0xc50ec1b43ce0a45000000000000000000000000000000000000c190e91d5ddf489000000000000000000000000000000000000bb98c9fa110988200cd0244bb3319d3600c7939dd025073fc00cb5b64e2b54539800c70614c1737f79a00c9992cd4becfb4700c5148fe7c6d279000c794244d08881a800c1bee53647930cf00c50ee8169ecb19f00bd597e56e4cc63400bd0daf9d066a54700b3909c884cb2769000000000000000000000000000000000000c515bdd35c3cca5000000000000000000000000000000000000c19cfba0807b542000000000000000000000000000000000000bbacd375a6b2a0300cf23afdfec168ad00c79d5b4e8eb233e00cd8858508af9ceb00c70c627fe79ed6b00cbce1ec1c60054c00c51b90b70a7479e00c9c86f7f8042b7000c1cb138d5196a1500c731f5de8c1721c00bd650eed42b9c8000bf3094f637ded6a00b384e185cd12aba⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨961,93588,0xcb6554fe58c540a00c50208994aa05d500c9de564b395092500c34de5dfa7fb80d00c917b3045eb72be00c15e838b19189db00c70fd69f05434c800bf134704ed1af6300c35be11813307b500b97a5ba5d57391f00bb58c41983e962900afdf4934cb9c720⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨596,99172,0xbdc2118ebd46b1900bdd019d78a4420100bdd95126ce46d2000bb18a695874669d00bb42ea1a861d5da00bb5afeeb106f08000b38b5e3b47f8f4300b58feed55f4193e00b704fcbffb7002500c7236459962e47800c1906e176d009be00c56fb15afe7dfaa00bfe7310c355043600c39425f20457cba00bddf98888f3c3dc00c16f3a1c9f6400800bb6a46e375758a100bdb35827e76ec0400b72a5522c72aca600b5ce0b2ef8f6e2c00ad67914eea7c259⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨322,100288,0xbb1a96497a8ac7d00bb2277b1a3c68830000000000000000000b7765d74119893a00b7a90edc71cbafc0000000000000000000b1393af58ed2de700b31a17faa17f76e00c370c0a529283b800bdf12da27d4e8c000c1cd07af0bb5cc100bd2c30436336f3800bff9bb43d5605df00bb27f43868ca8c400bdd43b62d74a16400b7cac660f42a41300bb2c6d194afecc600b384a334a96f52400b33889ed1ec43d700a9b87fa2dfa116d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨379,100448,0xb76de79361750c0000000000000000000000000000000000000b5051cf2caced2b000000000000000000000000000000000000af0ad0bb487329e00bfd1143202ef21600bb36e3cfe62fa1c00bf22cfdfb03a07b00b9781f2eb3c311100bd408ea1969592300b7757cb85eefb2000bb2b7a9510dd70000b520d549a57e13300b782acb1bc4f4d000afb5e9c744e22f000af825c5d9327ab100a5f2ff0ca6f89fe⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨458,100699,0xbd29a3386156a9500b789e5dd2a96fc700bb72fba3567257c00b5dab3716cde6a300b996336da4fb71800b3d290f397a44da00b77438a98c780c600b158faf2defdc0300b3c69c3ea8c2e0e00abb96b7b0be31dd00abbb63a3160a36800a1f8176e543fbcb⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨322,101845,0xb109dc577e7ff1c00b1121d9d2e428a700b117898cfcc72c100ad41a84c27f0c7300ad7270947efde6000ad8e3c3bac82e3b80a5a485ac174d1ee00a7b45598127278300a91e7d4f928b7e100b97e2eae5e16cb600b3f1eae85dc662700b7d5abbbeed96fe00b3271b75cb8acaa00b5f70ffc0fb429900b11b3b248aa8ec600b3bd0fa69eca3d200ad9fdf9244dd6b900affe55b43389dda00a9484da69e2593000a90491d021958ef009f732a9a7aedc59⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,102784,0xad4c677d6b8140800ad55b391e9db8fe0000000000000000000a9aafd11c902b0500a9e5514637574f50000000000000000000a35e7b9a589f9ca00a53679a8c49094100b5ddfd51eec55bd00b133ca7f198114900b52384d3fdab87b00af6a8b58ddb2d6100b337bc55532a1be00ad5c2c7e8b6ba6f00b118d4ea1e8075b00ab060f32690a4cd00ad5d0404e99518900a5acb02c7bfbad100a5657a5c2f177f8009be41590a9b49db⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨354,102913,0xa9acc4605718a98000000000000000000000000000000000000a7298beff886d48000000000000000000000000000000000000a12d10936fb0d5b00b32be19b53c4d1a00ad7f48341fa135400b16dfa480f8bfd800abc461a8b05980900af895717c791f7200a9b5b283ecbaa1d00ad65e9718a03f2a00a74958abda9e99800a9c18e0b900356d00a1e6ae349096f8000a1bffaa68ef935e009916d97d79683e8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨424,103112,0xaf7e1af1eca4c4400a9e3d8b1186e66e00add11c4e71f62c200a91cad22f4001db00abf12be300b384700a71116dbab16b8300a9bcc85668df6bf00a38a62bacc5c5c400a709c322c3e2138009df5d45690db170009f052f20dedcc450095225ac3dffd91b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,104157,0xa3389ab6505e16300a3424494f32b74b00a3489d5942e9a43009f74ddb1aad61fb009faca2739032794009fcc69272bf419a8097ef5648b750e590099f7ee616e34a65009b49a35509dab8000abe9884f933561700a73188c57b7150900ab26356d7c28d1100a562437946f1ec100a9346557ac6cceb00a34cf04a9c1f89500a70b85a04498166009fe09324985749e00a32efb430f40131009b792c97ae62456009b3ce47af591e910091b57760c5efdde⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨269,104928,0x9f8a201b3f849c2009f950a78c8c2b2500000000000000000009bf4f3ea05b5ca9009d1c06138b0a4ba000000000000000000095a1d441a09d9ac00976be10edb5d56800a9327800e4c696a00a37abd337ee44f300a76e611af92b01300a1b55e5c50142ae00a5807506a0675af009f9ca3af5de222100a354a90a0ed6743009d3255667adfce3009fa2c95b30a40830097f3034d0b2beac0097b73e9e4a24ffb008f20ef4cdea0b5b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨328,104892,0x9d00b5c0a36604b0000000000000000000000000000000000009960e231b9a00f7000000000000000000000000000000000000936a4a441585a7700a582752781870f2009fda8f52488068100a3cf0453de2d2b1009f130d8c1e6bcea00a1e93edceebf211009d05fb938a75882009fb6acf388c62db009985b61e18b25c4009d10e6ceba204b800952041f49a907b40095172116e577b5d008b51e26b42deee1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104969,0xa1efe935a79b7ce009d2dfdb313d8ece00a128a8d29e4a4ea009b5d723d24dbb6a009f382ec0e4fc13f00994a80a901acf42009d13a6b45dcd6d60095d900dd183499100994730caa9d802400912fe8e0cc74efb009149225e759478200874b329ec9c9012⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105612,0x95826fe4635011c00958da233024fc7a0095951b074d4b3710091d3a7cdd8f7b6200930a157380676c500931c519d45bc8e7008b316307047a638008d47cb3f9a1ca46008d9f85b95e12cdb009f3bb5297e1533300997f91a272e1148009d76832058d3f140097b71e8d10a6126009b84979e77c7ecb00959a0dc393e956a00994ed06a2a95862009327c753f36213d00957d3639ffafc76008dd729e8b79c7d0008d7423569ee3d880083f2cacbf0fa30e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105828,0x91d77bbd76769e50091e475f030b13f500000000000000000008f292ce3a82a2e7008f50fd078b2f6a500000000000000000008781e86efb20412008998574b3a6928c009b7bf8c86a04f530095cc7e5c695051f0099c1c68fd84bed9009507580c6925e300097d3ffb3e04da4a0091ed5a74dd67ad000959b45f43a3e733008f6b0a912b795430091f3499f5722895008b1cd44d6b368c80089571e72e736fc1007d069aa5d5827d5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105642,0x8f19206adb926190000000000000000000000000000000000008b700efd82acca300000000000000000000000000000000000083ae7b85715c1690097b9c9598cbaaac00930b94a3c481cf0009705faeb5f5e791009132d665261efd200951128f7699bc50008f1f39fc1368f480091df52d281b9eed008b9b56fd81d51f0008f190cb50241d650085f480b863ec78d008185e5e2bd87c0b00757921910483831⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106069,0x93fea83c9475497008f34c03b502515900932c7773f29c605008d5e59a3143db0c0091335bb1499c227008b3e4463c15a17d008f00da93967c40500879aa539887ce3e008b04bc80713ab25007ffafc097c9f3a200796c13286100f8c00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108122,0x8720b10bee243de00872f682714a327c008737bd19af182e40081e8a01979ea39800833a44d950bfbd700835cb5afbd285f900773939c23867562007b7f072334143b1007d062d6f41bdd6b00911c0f8ee9ae303008b54bfce74b562e008f459085bf3867e008976248129efc13008d3c948dff8a4fb00873d6a7295e80830089e075193c414c000837277bd5e2437300857d3b8d91308f4007d2ff40c1a630250000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110912,0x8315ff1c9a1bc250083231de6d91c3ca00000000000000000007dcbb333df3ce28007f29420e1716514000000000000000000071d7dea03c1427600778af764fa950e0008d24f5ad51c359b00875ba5b6c1f41aa008b4678f406c4533008571f1886135af20089328e130d06da300832bd2c201082370085c5c0d26e001b8007f52cec4b6e5e5a008186baec31998590079396d5a2ac0c390000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112862,0x7f0c92e78a2283400000000000000000000000000000000000079e682055974b4f0000000000000000000000000000000000006de693c4e77f00f00891d9e3232dd31700835068b0cc3e712008738c89206da84500815f7d383bb9cc800852065754ba4958007f16bb2713277da0081a6b1c9514e4d3007b303980fce4302007d77ad5b879ed460073d82c59ce33a0b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114167,0x850d1f47ca25e65007f3b67e70e65a4c008322f70757ec5f9007d44cca000b49ea00810730e6aacac9d0079f4c9a87258c94007d73e00da3bd5af0075e6568ae0312ee00792b5f59465422f006b22d8902c90f0e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 694759760395565894335634432371336716099309023600368595752598810

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
