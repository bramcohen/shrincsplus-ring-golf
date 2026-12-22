import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,65,31⟩
def factors := Factors.ofNum 4268 5156 4429

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d343dd4f202e73b00d343dd4f202e73b00d343dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨49,65538,0xd5d2e47fb4b3eb700d5d3a2e329200510000000000000000000d72e2664a30838400d730ba70a7fef160000000000000000000d7502955e49560000d763f92b615ba3000d90fefbbb4ca6dd00d50842704dca96900d96af9a8ac1542300d560df2ddc79df800d9e3fe6c930ebea00d5d42499065628300db41db27eba0b6400d7325d483d9cc5800dba447f88d988e700d770192c8d7533200dbc1a4f25f28c0e00d301491f97080190000000000000000000d7213159c2138f600d721a92e1aba18f0000000000000000000d776052eaa04b8f00d779440acb444b80000000000000000000d79e97948a0e22400d7b787f3065eb4300d5757684ccaa82400d54790ef25f909900d5f2726ab3a2fee00d5b54dc453eaca900d74c2c9c98ecd5000d721fad1b194cbe00d7b933bb9428abf00d77b5346ab5a37c00d91e29f9dbee4b900d7c6cb3c8021e1e00d91ea63ebb1718a00d3157a83427a775⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨62,65538,0xd735c957af457ef000000000000000000000000000000000000d7163967a0e0bb3000000000000000000000000000000000000d5154a3ceaacfe800db33022abfb44f200d71a3e35d36e50200db4de9bd513a95200d73105c0e9994b400db5d53bce4add2800d736be2eca38fc700db537597ca85cce00d71a87a473298c400db0cedd7cc3c20500d54026be5776b0500d735dce26b2d73c00cf73890488d183c000000000000000000000000000000000000d77fb773e575082000000000000000000000000000000000000d7582e42b43419b000000000000000000000000000000000000d553741a1f0b59d00d7aab0d63f2d46500d75ddf7976736fe00d7d0b3953a0b40900d77a06c8621b5b400d7e6e4c043181ad00d780eba7ab2208e00d7da3ddc100cc1200d75d99bec3e842f00d777009fe763cc600d589682c0a3c3de00d39b50887344f1500cfbc7d4377ee923⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨172,68868,0xd7c59c2b1e9c14a00d76193182edafa400d7a66aff26b607a00d743854583616f100d76f2cc5e27373900d70a9b2f2c249af00d71e02d93e3b61d00d57242f338f6fcc00d55730e877bfa5200d331856d69bd1cd00d10e777ac962ecc00cb8097c23819443⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨344,75860,0xd50307eaceb0d5c00d507bf7cc5f196500d50ad895bf4180b00d30aad3212944f300d324daed702140500d333c57b9f1a93f00cbea198e665a41000cf28c74504cb26500cf875aca368358e00db0e42d1a87769600d5c975fb20961ab00d9c41433b253caa00d576f44b12c258f00d95a674544db60000d50cf4eac09c9ab00d7d095352006fa200d33d3c99ea20de100d5cb649099ddc5e00cfc13c711ac1adf00cfa43925529f0e800c7199715785cace00d50147b1cd2546e00d505ff43c46607900d509185cbdb5f1f00d3085c8b37d47a000d3228a4695616b300d33174d4c45abeb00cbd811f4a21b24000cf24455e93bb5f100cf82d8e3c57391b00d77dc15d762428300d5c6b49a4502e9a00d7407eaa5dedce400d574a9b8993625100d5ec99c6b65244b00d50b34b1bf110be00d54bd26dbd4d4e100d33aebf30f6108c00d349412f73138e600cfbcba8aa9b1e6c00cd197201f740f1c00c70a4d7033bb76f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨499,80841,0xd1bef0fccfb500e00d1c6bb1ec727f580000000000000000000cfaa4b4bafe8ae500cfd12307538973d0000000000000000000c98ccf865c004af00cb8fe720dbc645100d9144f81aab64d200d3c8ce231aa018c00d7b0c56ed038c9f00d35d7c1ec05383300d7338c231a1346700d1cc1deedeadcbf00d57b932ed823cc700cfeabe92ee523fd00d3518e4c2cc2aae00cd194738771afc000cb8d32c9b8c02f700c35ee36a0a87c4e0000000000000000000d1b80c93739473b00d1bfcc57f2c3ccc0000000000000000000cfa151e4bf4e77e00cfc7fa1d035e7160000000000000000000c96b60f3936a6f600cb7dcc6bb9df1ff00d58803fca63173300d3c2f6e1a6cfdd100d5344bc5138ba1e00d358c8a7c55075500d3b776a8b25910b00d1c528183fbe29e00d31075a2794b00000cfe177822d6010700cfe69241b2517fd00cd0fcd1b459298c00c914cec6c863f5a00c3211c76803f6af⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨482,84387,0xcf5b12def23da73000000000000000000000000000000000000cd3ba6b1209aa7a000000000000000000000000000000000000c758a6ec697eca500d5e207ac3d35e8d00d1880ef0fc1ad7000d568d90e9d91fd300d11dd22e3c6dd4f00d3e4ed0c0629dda00cf602442c4e5f6600d3167a42f07043c00cd54702bc6de8d700cfba5792357794b00c930b2f78f6a85700c7ee66023cdff1900bf6ea3cfd94440e000000000000000000000000000000000000cf515689aa99656000000000000000000000000000000000000cd2f59bd9b1587d000000000000000000000000000000000000c72f72db7f301cf00d356f23880d41fa00d17f86c90ab721500d301f016b351b9600d1170c9c4052eda00d15bc69987e42fe00cf5657f84d33a6700cf91a58235729d900cd47d7b9bb5058600cd40e1d8a0eeb2600c919bd15e3fa27d00c55acab517f8fab00bf2434ac394c844⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨427,87457,0xd10b4658256d5ad00cf225dba0b536b500cf832725b774bc600cd9433cc93c17ed00cdeff665424391500cbcf434a8b0afbf00cd0a687b13eb0dd00c98af3b55de91f400c977f39ff3befea00c3ea8c1caafcba100c19374bb23ac7a400b9f218f5db8c401⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨291,90532,0xc90c36e68e6cc1c00c9146935e55963700c919cb520a4d71c00c559b9f8eceb6e300c591933b0d530c200c5b1659d07db52980bd95e4a3a0f451200bfd44960d18339500c13611cba98991500cff94a951f0231900cb8f7b7902f21a200cf5cb9fc0665fb700cb09f34f4de10b600cda28496d4c39e900c91d7637b0c7f7b00cb984fd9d15a81300c5c59704092983c00c7e7858ce90cb0700c16489776ae3f5400bfbb79d536c9ba200b7743124370c5d000c90ce0f0a31e51f00c915133ffa0af3a00c91a755c1eff01f00c55af29268246a100c592cbd4888c08000c5b29e3683144e880bd9d32de980df3e00bfd6b417e3093e000c1374727324c93c00cf4429fc9099f7800cb9051bd070be1f00cdc2325c7c6e44d00cb0a83dcb52f22000cd0f8886a0eb6f100c91e2041c57987d00cb0b9c0322b1b0c00c5c6cf9d84627fb00c746e13bf7faeca00c165bed2f3a6f7a00bf2659a47d8088400b777d3d187a32ab⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨376,92857,0xc545b43cb2a4c4100c54f088b18043e40000000000000000000c1b67785943ec5f00c1f7706f0ce49750000000000000000000bb6490f0613f07300bd480eb1dcd7b8400cd41399dfafd87a00c7f6b1eaa10dc2500cbb08cc812ccb8800c74640c0f69776a00c9fb26e99ba904d00c55586d2505ce1800c7ed6936bca0ffa00c3115b875d139fb00c540b2b179c0acb00bdc9dc7c54e22d700bd420c6e079c3a800b50376256d7d6da0000000000000000000c54e08455b0bcd200c557608261ac7b60000000000000000000c1c535f754db7b000c30323f83df264e0000000000000000000bb77fedefd43ecb00bd57ea03b14742f00cf6aca328c1795c00c900fe0a51db5a200cde884ff763b75d00c74da3e9734d62b00cd1e63294af6a1c00c55de177696f07500cb16a0b9f8e4aa800c318cf3ba93723700c76a31d0b0a1bb100bdd9f21f3ac75bf00bf6bb849c45851900b3ff00c0efd0b59⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨807,93728,0xc193c29e62fcf6a000000000000000000000000000000000000bf27c93858853f3000000000000000000000000000000000000b9314bf598546a900c9884f935dca36100c531c7c4919445d00c9062ea5e3d728600c38a6ccde1e9ed200c7327cc638973af00c19c99007ece8d800c52c42b92a76e1800bf4a43355eae81900c18f2669c1adde200b9fbe43c2bd29a600b9902523491164300b10ff3827271e72000000000000000000000000000000000000c1a944dd3712b00000000000000000000000000000000000000bf3cc8bf4b85dd4000000000000000000000000000000000000b95ff27f41e7ef100cbbb12df4f4d00700c53f75633622cdc00cb281b6f1af25f700c39cda9151bd02a00c95a252b5ea9cc900c1b23e66366c76b00c7531cdb601583800bf5fabbdbfc566500c3c2cc4230dd7da00bb19a6d1ac4731100bbc3ebf179e5c4600b162e0053f92bba⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨897,93961,0xc90bdd29ba07ccf00c18c0a786e3b66700c765190f39306a900bffff36f880787d00c59f9c7eba2527600bf0cf12f1b75ac800c391ef57568182e00bba9d5174f53c2100c10007329c75e7d00b731e63d248a12a00b7e7da76c2ffdc300ad815ac66c1d0d6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨533,99199,0xbb5d510885cd64f00bb681551e2aefa000bb6f2791eed0a3c00b7ba2a3b10fa21a00b7fb8b2bdebe96f00b91065d36e5fa0c80b1403ccfa14d20800b3400efddaf97d100b3a2ba6f08efa8700c3c30037024389a00bf34d124a8a16ea00c31cad57c566ac700bd7825b580d5b6800c139bcd9f3d856300bb73f8e1a1f1a0000bf1f143d198356e00b91c379485a9e6b00bb5a9dfb4c58fab00b3df1d6c2a8b2f600b377f737076602c00ab1ded0aaa52dee⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨323,100122,0xb7bb85d1e04c63200b7c7b54273362fe0000000000000000000b5298209907642e00b55109da959d5ec0000000000000000000adf6227cd85e0a300afc2b16285db8ba00c11ee5cc260fdb400bb82611229ea49400bf67892a89c477b00b9d3fabe9e9224f00bd8c200356d066d00b7d030ac6b35cdf00bb7163811e018ac00b56b5238144ad7c00b7df715a634420f00b1372d40902205500aff29e1887edc6000a761ae12d7e0616⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨377,100233,0xb5218e9ed64a61f000000000000000000000000000000000000b1a0694b577fd3a000000000000000000000000000000000000abab2beeb7d060200bd6d561566bcdac00b7e7f753bc10dcd00bbca116d6d1042800b72812f6985735a00b9fae16f7f7ca4c00b52778a07a3e97400b7dbee3fc1251cf00b1cbed6a8234dbd00b5350a5b9239f0b00ad5dddcffc7f1a000ad35e3c3617087300a38f050bfbd0f18⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨457,100537,0xb9d7ac896592e9100b537c21f1993a0900b9267ae8d89632a00b3787a18a828f3800b74337c53ea898d00b17325fbe2bff9300b528f7068c108f400af135a397817eaa00b16b7931719f9b600a961246e6f8caba00a9630d7d626f97c009f9397eceb3904d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨320,101769,0xada86b7fb51c17c00adb58dab504650000adbe2dd8b484b6000ab011ac80459ada00ab280a89809066200ab3e3a07444ca1c80a350a4bfc485d5000a55d1550af45c3600a5ca66a5a6d8d8400b730b69388fbd0100b18c6970c80567100b576c63cce3d56400afd656c81754b8e00b391e11377bf10e00adc40e434e8a91000b163fa4c7a5e69600ab4c4e07a6ae8a900ad98ac56a2ef30000a706a6f3992f0a400a5a207e505e4d07009d293fbe283b124⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,102778,0xab09cc10dbc3e6300ab1135a8f2e8b850000000000000000000a755a0c2bc632de00a78436b9e5865d90000000000000000000a1185dff435c28200a1f0e67ff3d92e600b37e93aa50b55c400adebdfdc6017c3600b1d2b342f9c870a00ad21bbee786a09000aff333144afff6700ab165ea1c15841a00adc1d83a6c01ca800a7a333d1fee782a00ab17a4a4b2bf42300a35705ee0e1565500a31e72176700a980099833a9bb73466e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨353,102952,0xa7573e0379addb8000000000000000000000000000000000000a3dc6725c8785a60000000000000000000000000000000000009de1de3f5ed948d00afe1375e5fd46c200ab32f3683f210b000af25895168c1a3200a96a2cf24a4f82800ad3b680159e5df300a75e5fd8685277200ab1eefe1ea4a32200a5079d4bac8bdfd00a7685bf5c9cd662009f8583be8c233bd009f6720b45a0bb300095be553fab620bb⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨423,103177,0xad330adb08bfd4d00a7840a5810dd09100ab7583459554f6100a5c8592c809396f00a98f0bbd41da25700a3b5937fe2cc70b00a764d1a88843b1a00a13bd9af67c7d4900a3aa383687661cb009b91b83a62776e0009ba2ed82e7955620091d0e80bcc4480d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,104238,0x9ff53296612c37800a102574209928ae00a1076cf4944f855009d2abb9d7ffa4a9009d576564f7bd4a8009d70d834ae8e03580958c7ee7c3e5ca60097938b517a66555009907f31e9abb46e00a989be57b1487e200a3ea86414f50edd00a7d8eb8e9ab92b200a31c2b3a817a89500a5ef60966addf2f00a10ae3cb0a7b22500a3ad6f15c66450f009d80fe457fd26f8009fe60f5e93d837c00992e00bce022c480097fc0cee0ba73c1008f5dff8a5b86ee0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨268,105019,0x9d3c1426492bce5009d44d3c971b7dcf000000000000000000099917cc47a291f80099c73b0b512909e0000000000000000000934ecf4c90146fe009523755302a7e9800a5ed559a31c4e2b00a13038544b558cd00a526a2c9eae05c9009f5f04f3ae1cbba00a334ec5757d45f2009d4aead459508d600a111848d6a9d47c0099eaf895c4af814009d5002a2a8cdeec00958fa5cd1c5de430095606722f0a2481008bceb4025ff0bd3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨327,104987,0x999be21413ecb70000000000000000000000000000000000000971ae42e3b8987b00000000000000000000000000000000000091225c66641e29300a3372f4ac14d036009d7d5b7d030bd0b00a1747f3e9b79a31009bb9ac94d69006e009f89422a742fc770099a45695217a992009d60516810f97d1009738657247eec4a0099b607f6a7b248f0091cde2847379a1d0091bffebc233ec2e00890eb781b9a0abe⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105067,0x9f8f72e201983670099e586edd79e655009ddd78cda44d34f009918a8527f06e17009bf603a64407af30097093804df1f5700099bae654c0c2c9800937b49fd152bb7d009706ab847a6ba13008de73e216a0adc5008f0840f285871cf0085098695a511e0c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105711,0x93363692986e78400933f32b3a5da8bb00934531b1397a46e008f772a27328f08b008faae52d8b29342008fc823bbc5c33f50087e9ee9730497bd008b06d90a633e567008b4d2c4c38b3eaa009bfcc26e403fad600973470dcab7cb44009b2d7bf64244237009560ca9ac9810fd0099388b9d9b03c510093492a360a137b900970d1326dd2af8a008fda84ab6ff81bd0093322cf23904631008b79c6c7e603246008b2aeddb8044ece00818ff8f295eebcb⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105926,0x8f7a99be392769b008f850455378f30100000000000000000008bdcf35d96e11a0008d0e681801ba15e00000000000000000008535a8b11fecef60087478307d1a35cb009932405e64566b000937268bd173760d00976a2e4d89dc9870091a745d2142f52b009578870ddfa64f7008f8c2795b4adafa00934a9f481f0d77d008d234d3a2e52eb0008f911ba2cc6f7cf0087c8d7acbfa8eb4008713b9f1e29510e0079a5b3bcc8a416e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105740,0x8bc399373a38b3200000000000000000000000000000000000089276988d94a1aa00000000000000000000000000000000000081597b7e7f4b0f20095642b25ea986a4008fae95bba7a7d6c0093a607d19383834008ded4f7fedb86ae0091b7a7adf315d90008bcd64a25442081008f816b7ea85a56200894a21a67672e6d008bc3a60fe14fc3800839177d4c485ecc007f39ac4d8c18c7700732f0ee1da1b572⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106169,0x919bcbb2d7f66bc008bf0f56e2cefbd7008fe4255e60cd07c008b19b32e0b4a527008deecec8d3ad4ae0087ff5d903cd82da008b9d26340f3b563008549a3dfb37c01f0087a31340269319d007d96e42be046bc800772529ce268ce8a00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108225,0x83cff0db626ec730083e795888190c870083f4f8940229093007f8854ecf1a1ba3007ff8a5068438384008117f81c95afb5e0073f6c5995f527880079336840aadf4290079a4d512649e8ae008dca3c26024ee480089124a305745d79008d0658e57f43f7200872ce408ec18cd20089fdc0a45b331470083fe17b271f3ee30087827ad6bb9de3e0081296f65cf9fec8008332742db4344900079e7e3740398bfc0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111018,0x7fbed42a411bc29007fd3e96d539bc1100000000000000000007b712fa38c74174007bdd6a6eb69129900000000000000000006f7ab586dab5a8400753cfd1dfc0cc020089d8ad987a1e8a2008517e4c4878c08e008907202624460e000832990d05963caa0085edb193678b9db007fe1e70081c8ae200836d0f0f8e9e755007d10105552f6a15007f3a212ca44af4a0075f7186a038adee0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112970,0x7bafc063888fd5b0000000000000000000000000000000000007786c4479cad9780000000000000000000000000000000000006b868352bcef5100085cce91a48a0aaf00810ee42022fcddc0083f844fdaaa0995007f1ac4cec64f3890081d086bede5bfdf007bc01343e8152b5007f541ffc6c9ae910077e8ab088db2b62007b2e0e71ff0c41c00717af3e813896fc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114277,0x81b25c78e2059ab007bfc09fe8217edc007fd52b1aba7e7d7007b0556a1a8cb532007da7fe15afcdc450077929506d6e3cb2007b2b460a8e226c2007386a79dff093cb0075e170169fe27920067d2d96bfa99da70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 279624027917053767155508342699794258910076773852346871311981281

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
