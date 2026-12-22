import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,68,27⟩
def factors := Factors.ofNum 4261 5115 4417

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3414a05c20924700d3414a05c20924700d3414a05c20924700d5414a05c20924700d5414a05c20924700d5414a05c20924700d7414a05c20924700d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨45,65538,0xd5d4b54f6d76f5b00d5d573b2e1e30f40000000000000000000d72f6e99d07f05400d73202a5d575be60000000000000000000d75229840b376a900d765f95987fdad900d910f6c8c8373eb00d5094142097640600d96c5a36cc3557000d562350c600829400d9e5dd72322de8100d5d5f568bf1932700db432cd3c9647b200d733a57d6b1392700dba654c48890f3700d772195ab4173dc00dbc58fc21744ad600d310b0863cf25320000000000000000000d71fcd84e2b860d00d72044654bf1bff0000000000000000000d774593014c881c00d7779170d73b5c10000000000000000000d79d653f2cfcc8600d7b622d9163d9e400d573e4b08e6442a00d545f3ceb3f78ea00d5f05c0758d77a700d5b32872f00f57300d74aceb2298fe9100d7209562b1c905700d7b77d9847839a900d7799c7b6ee1e3f00d91d48e705b1f0600d7c547108cffca600d91f09c8b7c69ad00d324625614d5bf1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨58,65538,0xd739124d91fd674000000000000000000000000000000000000d71a0c673d219ac000000000000000000000000000000000000d51de3f528e495900db35a47b47936fb00d71cb11eb0e4f0200db50f5e7d224b7b00d733dbeeede71e700db60e08b49545d700d73a080f03438d800db57a75bcadb06600d71e5ed0ab4a43300db11fd00e7d5ca300d548f0bd0ee39e500d74bf273c2facd000cf97b36c70bdf85000000000000000000000000000000000000d7806d609482df4000000000000000000000000000000000000d759e1caef50af1000000000000000000000000000000000000d55ae9c7cb1f27600d7aaeb8dc436fbe00d75dda88f42a3fa00d7d1324945d034d00d77a3d94dec781800d7e7e6b4fa5f2af00d781a04595a729200d7dc3b430b4ddb000d75f4774f81114e00d77af1fb60022e300d590ac4dac2612900d3b541ecfd1f4b500cfe39d493bb1649⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨164,68778,0xd7c8dec5763334800d7642ce1dae357900d7aa36ff7f3e3e600d746948fd72cb5800d7739479c12120800d70e276b093dcbf00d72303ce78c7d7000d57a22042d3153600d5618dbde600ba300d33f762bf7aa3e400d128598ed6c8dd600cbb36105f2eddf0⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨348,75666,0xd50a9e062db5f8900d50f65a9e9aa23700d5128950b1288d600d31620c3a0da6df00d330dcf7aeeccb300d34018b381f8baa00cd0d929f479571a00cf3cfd9e449a37200cf9fe1de5d30b7b00db13174ca4941bb00d5d21290d39328b00d9cd9fc5426b6b100d57f639a67836dd00d9636b4beb8364100d514acd66b5384a00d7e053bb7ac6c1d00d349c35515bb67f00d5e1ef1aadce23200cfdc679fe1991a400cfd8203243899ba00c73bc1198ea9a6c00d508b6933c3d4e100d50d7e36f83178f00d510a1ddbfafe2f00d3139727eb9646d00d32e535bf9a8a4200d33d8f17ccb493800cd03870a5704e4100cf37f7d3cc51f0600cf9adc13e4e870f00d7816b5aec5b18c00d5cf190b1d198c400d74493fa8e90cf700d57ce892f647e0b00d5f53b6803cfc9400d512c56379dada200d5542a343a0edb800d34739b9607740d00d35655a8cbcba9a00cfd761d56950d3800cd392ce24bdcf6000c729c787b8f89b3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨511,80579,0xd1d2fab45402c2200d1daf7e0e334cbf0000000000000000000cfc3014d8f88e6300cfeb2319b0df2060000000000000000000c9b74515b6c52ba00cbb06193eddd0c300d91d0f9c015981600d3d7db2dab2a8d900d7c0311810c943b00d36a8ac8402e48b00d74037dfeb8c1a600d1e07dbc0e6b3ba00d58e32fb0c06aa300d102caa8349f94d00d3666cb7c3f120d00cd2ddb5f17ab2ae00cbbc8cdf69496a200c38cf100b18bb710000000000000000000d1cb5d30d38196300d1d34f17b25bfcd0000000000000000000cfb8fce3428f46c00cfe0ea9b1019e940000000000000000000c99132ff04f242900cb9bcc7cf25668300d5911f57d2a9e4400d3d177ffb9022ae00d53ca5c8323d80400d3656178023e5e100d3c5c43a73dc66700d1d8cd44dd7318800d31b6bcec8fe38e00cffb3bc590f6ce300d10015c4816808a00cd2317a2901b33400c933152f7e27b7600c34480140d896b0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨485,84116,0xcf6f6603628962c000000000000000000000000000000000000cd51d4bdb82d3b3000000000000000000000000000000000000c780377c7cede3700d5f82a9dbf159aa00d19a9731875186300d57ad78f8bc8c6b00d12c9341e266bd700d3ffb5b624accc200cf74a9f33781d4800d327e74154a876900cd6bb59e063719900cfdb72e9b061a9b00c94cd40862c284b00c9177ca1f91548900bfa4f31cd6abb0d000000000000000000000000000000000000cf64791ce0c551a000000000000000000000000000000000000cd43e3f8b33bc38000000000000000000000000000000000000c750b7c121c423a00d363c2a5085e5e400d1911f7d159250d00d30c917c35ba8f800d12506e76b9ea6000d16bf19e1deee9900cf69ab741e1399300cfa734d13f8bf3300cd5d70ec200fb5d00cd55ed21d8d618200c932696fa69ddac00c584b122bf0010b00bf4c8394f616b2c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨417,87199,0xd118dba3ff15d4900cf335978f40b71a00cf98461348e5eb200cdad72bfe5da17500cf06d253df70a4f00cbef1e040bd1d6500cd1c672455a5b7f00c9aa5dfe9e6c57100c996d7393d1ebac00c511d097169edee00c1cbce8b130c92900bb23243de5d8afb⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨282,90266,0xc9229799a4f2db600c92b5a311e8728900c9311b0fdc6099300c57c5494366c74800c5b89f11063886b00c5daf96d4ba5b9286bdd36cbd0670ef200c1086210899a43a00c15d24f5e0732f400d10e45229c6f76e00cbabde0e3b9500e00cf765aea9a8ad0a00cb1dfa1cb398cc000cdc39a065c7658600c9350684bb2243700cbbc2d424281afc00c5f0c60341537b400c90df49470d4f7a00c19104dd850d18600c1024b2d890a2a100b7ba721201fb47000c923502979d420f00c92c12c0f3686e300c931d39fb141ded00c57daae1feef58800c5b9f55ecebb6aa00c5dc4fbb14289d186bddb9920c24f66700c109bdb9974d09b00c15e809eee25f5400cf592ae57747d3700cbacc4c7410459b00cde1014d3a5697000cb1e9640479598100cd2397ee8eb0a7500c935bf14900389000cb21a7c777e4eb800c5f21c5109d65f200c767d54d72c117100c192608692bfde600bf550deeb845e6900b7beb23990c049a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨380,92554,0xc565d67b92e4b8300c56fe64e7c185e90000000000000000000c1e9dd6ba0643ff00c318499302a524b0000000000000000000bb9b034918ff1aa00bd772f0889a95c700cd5be185c80d61d00c910935928a703200cbd647d1064b5ad00c763659f035a99d00cb1551306a374de00c576e6c1713b75300c910334fcb1d9e200c32fd3c10a2dcca00c5678decf57f75000bf04540897974bf00bd7857c0c5a8ae700b535fa80f43830f0000000000000000000c56f3ffebb5635f00c57954163ecea260000000000000000000c1faa7d2998407700c320bc7f2863a860000000000000000000bbb5cd85787e77900bd89857e22798fc00cf87275b4427cbd00c916e7c962e681f00cf0863a7f735e5300c76bb4af385f18d00cd37d001c7ed9f200c580577195f3a5100cb320f31c00995400c3384f623221c6800c794477c672907c00bf0da008238c84800bfa727eb283ee1d00b52faee25496572⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨798,93388,0xc1c1d3ae990a64a000000000000000000000000000000000000bf4ea0afcec6e65000000000000000000000000000000000000b964b1faf4d5e1100c9ae9036ee05e1800c5501bb6ba5ec1a00c920fd35c80b81400c3b3ad320a91a6d00c753f37cf52688200c1cb7628a59868a00c5500745886062100bf7478a29c1b55300c1c547432ae1f5b00bb257061c1eec7600b9ddccc47152fba00b14a02d7920dc78000000000000000000000000000000000000c1da8a78dc0d712000000000000000000000000000000000000bf670130e87589e000000000000000000000000000000000000b99df96c1d9144200cbe41ef743316cb00c55fa887562dd5800cb44efb4f0a5af800c3c8b63ffc06faf00c97e3cce88450b500c1e4549b16836fc00c779d3ad168f1f200bf8d5053e2ccf1700c3fda9586dbf80d00bb462123e5ed0f400bd0c9dda8065d3100b1af5cd3ca1988a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨882,93602,0xc928d40b343cf3500c1ba900a3f9ecd000c78d7dbd514f41900c11f88eb46a5d9f00c5d19ccc08c1dad00bf30b334c68b77400c3c66ca7618f19400bbe95e0993b233c00c125ed5519b730500b76b6f201ccfc8700b926bde9e4b613500ade136fc87ac289⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨533,98680,0xbb913173df3f18d00bb9d54de5d99e8f00bba54dbb05e6f8b00b902dbc9fa09a4d00b9284d54633238100b93da30a3955ffa00b18464e0498ee4700b381b389e4252e400b3f6bca6ed0d97700c3fb05ab32807d600bf5c3d3919d9bf800c341fa12aa3898300bdab07ff14e175000c165d69b42bc19900bbaabc27f844dbb00bf4b59863d8452d00b94b2cd86f1244e00bb98991958ebfa000b51f2e8d293746f00b3cd47458f0649100ab6931095e07e72⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨324,99593,0xb9033559d713fb500b90a2999e41660e0000000000000000000b5627dbe4cbd96900b59038bd618f85b0000000000000000000af3760f115a4eb400b11395050fc97dc00c1483d8c948dff900bbbb6c5c3d651ca00bf9ddb914fda38700bb0e5d6fb776e3c00bdcbd2e31ec382400b90f007e831ede300bbb1b706459da4700b5ae9ce058950c000b91e9957858b99900b179f5e05e295d100b1396bbab75528a00a7c688ee0dae25a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨375,99706,0xb5584d5c793bdbb000000000000000000000000000000000000b1f7c284161a6f2000000000000000000000000000000000000ad0d4673ecc635a00bda9a47f54f2a5600b91d20f2a27d19c00bd0c733689a770b00b75c5121c649d9700bb2b7c99c3681c000b55f26014238a7a00b91c3e1611722c100b3155023543c33900b577536ad20faea00adb1e5710b7c11e00ad8fcbfb507e80300a5077639d63d8c2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨442,100022,0xbb17faec3ff6d2a00b57342611ecf33600b95facc3a2926ff00b3c3476d10fad1100b78522efb5e29f200b1c17a86df9b9fb00b5698acb664d8f800af530ad74abf2b200b1c307e69fb1c4500a9c4e439ac18ec300a9d90453705c49200a1171fffd48f12b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,101221,0xaf075cddc81b8b300af0f50bde1b474900af1489d8b10140a00ab46e393d9be89f00ab76d4e84df91d800ab92261557faacd86a3cab8c97654bfb00a5cecfef34cb4ba00a72d8106abfeee400b7712a1b0fe80ba00b1e2044c06ffa7d00b5c8f945bfa31d500b12006068b4ad2600b3ee8cd0283aced00af1818ce93f6e7700b1bc0555bb0435600aba37bb3ba075bd00af05a1100f5b1f100a758678d2adba3500a721ff9da0d7e6c009daee4d7bd92f76⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨283,102144,0xab522cc4a23964900ab5b4c88c88bf9a0000000000000000000a7becc7d6e8cdf000a7f8fcad08645f30000000000000000000a1865e15afc4a8d00a354141058f9b2b00b3d988dc2d92fb700af31bd7231d48bf00b322f73f42d52ee00ad6b2dffd99213b00b13a8490c90c36100ab61a5f8c37d3dd00af1fb7865af768f00a90fd587de1cf3400ab6f29a146a8dbe00a3ceca51e5989b300a3997e2d8e1c641009b210503bf9d043⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨339,102226,0xa7c018eb16090a3000000000000000000000000000000000000a53f9b8869dfedc0000000000000000000000000000000000009f5a3311c1e587200b130e2eae964ca800ab86e26a8a4681c00af77100c797157400a9d184da29ebd2500ad97bb828237f1c00a7c90cba6caa87d00ab79046b6e1428500a55fdc564022d1c00a7e6967896265f800a1113cbf679ff5a00a10d4ce3cc9572f00975938f236309d0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102365,0xad8ed5bfd5e1da700a7fae1a80de399200abe9aab677232b200a72d2218ebe68a700ab08f51cd87731900a52580e385b7a2900a7e2a111b885e3500a1b3876d85d5cca00a529a31baa28b29009d26e2cddf9e104009d445331b4803a800935da14bb6eb5b1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103003,0xa14d16afd00577900a157081dd293cf400a15daaceee833d1009d9600392632542009dd166e3bb2d035009df2fb8844e856000958f2bd98222b2a00990db1b9bc18aaf009962d15c74985bf00a9f3f84c4adfe3500a53c63a2d98646c00a92f8f26ad3ae8300a372dbeaf40156500a74266a64d8656700a1620fbc3a2252000a51c228a5f2f9fc009f040b0d596930d00a147dab4e193f3a009998ce9b1c1183c0097df16e5ea2b9aa008bc354f54077e68⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103640,0x9d835fccb42c201009d8eac560f941c0000000000000000000099df699d264cb5f009b136d47fe7f728000000000000000000091681ce5c23b68100951d35c23c38ee300a7235c994afe05400a16f5fa706911aa00a55fc10b31bbdb8009fac574d78d2a8600a3742b7880447b9009d966bc2979329e00a14a8310c3b68b0009b2ad3796f1d189009d8aad76fc0433f0095b0fa9669f9174009138e33bbfaf504008533af59e2ba485⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103964,0x99c1680dad09236000000000000000000000000000000000000971bdfb7311f9340000000000000000000000000000000000008d6bfe209339b0d00a34f6e3c85be43e009da65a7a40a0ca800a19343dc9ef834b009bea21420790135009fa79623474dcd20099cbaf93acbb2ee009d71a4783b738100097416a764ced14c00999fa25ac703a5e00914e236f1a3f5d100891d3bbda761eea00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104969,0x9f7a78f300b5a110099daa3acb2f1ee6009dc0d3cadfdebbc00990eb302b2cda10009bcab830e77c5600095e76a21de9a0ac0099788b642431d0400932beb3da1a693b00956375e2aa866e60089a706980ed61ad0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107533,0x919d62e1efde5270091b3ec11969fe190091c0ae99c1a5c0b008d367f664b5d15c008d9caf226723162008dcefe0ff36b4480081055aa92da88c800853f98cbaefafbd0085b5850316d26f6009b95557e04fb2460095f72e0da4fcec70099d16978eb4237d009513c0ffdb689f10097bfc189a20f7f20091c96059643cf2a009547030dee1d4eb008deec65938e39cd008fb5792a6d96e510085fb3c178f7809d0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110924,0x8d6f16dcb2bdee9008d826ebb673147a000000000000000000087fa154ba551eaf00895ba0c53db3e7c00000000000000000007b89b9ddf44c2030081498eec71d430a00978ce3ece4ff61a0091e62fd0f2c82fd0095b820a2d298c570091001f0bcccbc1100939457562d79ac6008d8f41529b5e96600911af5d2ae1f9a3008995dee006a3a72008b98b288a9ed42b00830585b5d56c65f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113593,0x8943b2e2d76d45000000000000000000000000000000000000083e53c55ed8194b0000000000000000000000000000000000007795ff7c9b35848009369abe84c0e28c008db67c24c1ac78f0091873e27bc82f06008bc1aec38367fac008f5d29a6476bacd008951e9c0c336b15008bde459f47f6950008544803d00ea0d300876d3a508705c9e007d89fab867683ba0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115507,0x8f39fb212dc5343008979e027b1ba2a3008d4d8937d296b2e00877bb30f79f4661008b2250fe31b3d6c00851352a85f60c2700877eed3ac48fbe1007fccfef34cf2a22008315a07236ae54c0073e55c7d01afec50000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 206817506782860662523403580297142322386486942491965465481126431893

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
