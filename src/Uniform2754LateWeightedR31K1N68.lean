import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,68,31⟩
def factors := Factors.ofNum 4261 5115 4417

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3414a05c20924700d3414a05c20924700d3414a05c20924700d5414a05c20924700d5414a05c20924700d5414a05c20924700d7414a05c20924700d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨45,65538,0xd5d4b54e59c074f00d5d573b1ce2c8e80000000000000000000d72f6e9915dc18600d73202a51ad2d180000000000000000000d75229830e98f3a00d765f9588b5f36b00d910f6c831cb84300d509414173025f500d96c5a3600c0eb400d562350b946db2b00d9e5dd711e9956600d5d5f567ab62b1b00db432cd30ec18e300d733a57cb070a5900dba654c38bd452c00d7721959b778c6e00dbc58fc0c119fb400d310b080e58948c0000000000000000000d71fcd84369164e00d72044649fcac400000000000000000000d774592f2bb72c800d777916fee2a06d0000000000000000000d79d653df185a5500d7b622d7dac67b300d573e4afc16a1df00d545f3cdf815b9a00d5f05c0643a8bc000d5b32871f1cde3300d74aceb16dd996500d720956205a209800d7b77d97494226800d7799c7a85d08ea00d91d48e6598af4600d7c5470f5188a7500d91f09c7ceb545b00d324624f693dc30⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨58,65538,0xd739124ac9ae4c2000000000000000000000000000000000000d71a0c644da8d7e000000000000000000000000000000000000d51de3efa3d0e2c00db35a478e41d54400d71cb11c705b1e900db50f5e520f0a5300d733dbec65c9fd400db60e0884c0fdd100d73a080c3a6971c00db57a758916720100d71e5ecdb971d5400db11fcfda2ec9f700d548f0b7720070600d74bf269113c0f400cf97b356f404ef9000000000000000000000000000000000000d7806d5d2004aa6000000000000000000000000000000000000d759e1c74ac2922000000000000000000000000000000000000d55ae9c0f43388700d7aaeb8a7a117fd00d75dda8627e040800d7d13245902e68400d77a3d91b9ba84900d7e7e6b0db18e1200d781a042207b5f000d7dc3b3e9785dc200d75f4771508c20100d77af1f6db8626b00d590ac46b77e8aa00d3b541de79d6d7600cfe39d2ee671ec8⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨164,68778,0xd7c8deb4107731500d7642cd55866f5c00d7aa36ee9f6c53e00d7469483d35b47700d773946a17f0b4400d70e27601f9cd5200d72303c0eef5bbe00d57a21f2141f09300d5618da9863f9a500d33f7613d39f53100d1285965b09979e00cbb3608f4cbbccb⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨348,75666,0xd50a9de4a9999eb00d50f6588342048400d512892edb283c700d3162095229ee5e00d330dcc7e91eb0b00d3401883018527c00cd0d91fa0079afe00cf3cfd3ddc45c5400cf9fe1767bc8d3800db131730e89655000d5d21260702e2ed00d9cd9f9451b066a00d57f63705803e1300d9636b23181cc7700d514acb47f3557200d7e0537cda0254800d349c3241ed76ca00d5e1eec950a234e00cfdc67336d5fb2900cfd81f3538793c600c73bc0e7b3b1b1200d508b673caaefe500d50d7e175535a7f00d510a1bdfc3d9c000d31396fc379950000d32e532efe191ae00d33d8eea167f91d00cd0386705f4fa7700cf37f7790bb0c1000cf9adbb1ab33cf400d7816b34270d35300d5cf18ddeef560a00d74493d841a975c00d57ce86b961373900d5f53b2e9cc676300d512c543a04ab6d00d5542a07fec709200d347398b33d1d6c00d356556f0423b9800cfd7616e9ccaae500cd392c2fd5582db00c729c75ac404f11⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨511,80579,0xd1d2fa24a28e78000d1daf750587b3e50000000000000000000cfc3009758bf3cc00cfeb225ee55c5390000000000000000000c9b742f143163e100cbb0605b4f47fff00d91d0f5650737ee00d3d7dab6e1d444e00d7c030a4290f70c00d36a8a67296713900d7403785874e5e500d1e07d2aeed75f600d58e327b2ca9b3900d102ca4954c804600d3666c26b6871d900cd2ddab57ae804100cbbc8addd32a20d00c38cf07265e29400000000000000000000d1cb5cae24afbca00d1d34e943689bfa0000000000000000000cfb8fc3eaced7ce00cfe0e9f21f01e180000000000000000000c9913121ea371d800cb9bcb69be25d1500d5911ef604d8a4c00d3d177939da1c1a00d53ca5769d0888d00d365611f94f429c00d3c5c3bac8dc97a00d1d8ccc0d52268000d31b6b73febbf5500cffb3b19d00875100d100155c99fcaa600cd23170c30fe0cc00c93313abae9008300c3447d27c1b42f6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨485,84116,0xcf6f64d02332de5000000000000000000000000000000000000cd51d34fe577c2f000000000000000000000000000000000000c7803322210a76e00d5f8294d02bb0f500d19a9616c1a6eb700d57ad6847d1e30e00d12c92662dc0e9f00d3ffb42ca499c2600cf74a8beab3d5e900d327e63e2bddd5200cd6bb429ebfd9d200cfdb70d123909cf00c94cd1abb33545100c917790e61be1d000bfa4f1c4a7cfa3d000000000000000000000000000000000000cf64780b923ca54000000000000000000000000000000000000cd43e2b2d1ffe2a000000000000000000000000000000000000c750b3b5e5f267400d363c1b8056485e00d1911e811c83cfb00d30c90bf8f61c3800d1250623bf0074100d16bf08700d05f700cf69aa619f4975300cfa7335f177693f00cd5d6fa07eaaad200cd55eb9e0510cfa00c932673edf6f47f00c584aba8057b4e900bf4c7a5f639d7f3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨417,87200,0xd118d9caf3c277500cf33578fcaab68800cf98433a3e5171800cdad6fe19f4dac500cf06d04d3b2c05b00cbef1a295e940ad00cd1c64945a0ba4a00c9aa599310bf3b700c996d2331b6218100c511c9c3abbfdaf00c1cbcc01475cb0f00bb230f9ad022870⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨283,90266,0xc92291896f78f0700c92b540f73fba3600c93114e2baad01700c57c485a17ddf6400c5b89236e570ca200c5daec37ff26a5986bdd2ead5071746500c108524329cc14f00c15d130b93bab3e00d10e411915703ed00cbabd7690fa597d00cf7654e13efba9200cb1df548e00402300cdc391c9b2932af00c935004fc9bad5400cbbc235e631b11b00c5f0b8941a4862400c90deb6ec78226800c190f1a82b4e50200c102015ce08267d00b7b9f415887e2b500c9234a009d2b1d500c92c0c86a1add0500c931cd59e85f2e500c57d9e78f13d13000c5b9e855becfe6d00c5dc4256d885c2486bddb14f0e61cfef00c109adb848b82b100c15e6e80b2a6c9f00cf5925c325e1c1a00cbacbe03e0fc19e00cde0f9964e7c3ea00cb1e9157dc56de700cd2392a4ec70d5100c935b8c6f76d02200cb21a1621be1bd900c5f20eb2f3a77ef00c767c9564bda21100c1924d1d4a3a66300bf54ad67d4c29ce00b7be32d93aa9855⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨380,92555,0xc565c52ae41073d00c56fd4d33f51af90000000000000000000c1e9b9e0f7a109500c318371ad718e850000000000000000000bb9ac677c87f4e900bd76fb089d084c800cd5bd576c9852c100c910898dab0044f00cbd636316c4b59100c76357a934e241a00cb154561018528700c576d528eba34fc00c9102541018636e00c32fc0d473abf3500c567734b2de4b8900bf04375a2db566b00bd7817fcb245af100b535af94ebd1fa80000000000000000000c56f2c27182b92800c57940137bbf7d60000000000000000000c1fa7f9bfa7103a00c320a7af200e4d90000000000000000000bbb54ea5cc668f600bd894be45ee42df00cf8719cc482654e00c916dc55df3866700cf0859bf910dec400c76ba4887e1ed0c00cd37c2ba4a8d90c00c580435126a47f000cb31ff634f8ec0d00c3383a1c8d36d0800c794298a8fe223d00bf0d8087e918d9000bfa6e03889128a100b52f65f66fb4e00⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨800,93389,0xc1c1a97f27f16b9000000000000000000000000000000000000bf4e74483437d14000000000000000000000000000000000000b9644f7f642de4d00c9ae73092d8a66000c5500415563bb1200c920e7e28a178c300c3b38b7a517b5f900c753d6da091a5a700c1cb4ba276db68500c54fe4fa788278d00bf744ad32b1766d00c1c5071b274a63400bb25301817ca87300b9dd195c35e482600b1494c8b3764cf9000000000000000000000000000000000000c1da56fbb50c12f000000000000000000000000000000000000bf66cae2005cdee000000000000000000000000000000000000b99d5fb6087e39800cbe3fe2859cc95000c55f8b67e14de4f00cb44d7ba9ff4e9f00c3c88cf4fb0d52e00c97e1c9bb82c39900c1e420bcc6910b800c779ad1e006ff3700bf8d187d5e9d87600c3fd61356ff58c200bb45d1990b017a700bd0c38fde31c53900b1ae302d96a5500⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨884,93605,0xc928ae90fd030ea00c1ba4ac8f6ecf6000c78d470739ccea600c11f579b5ca1ff300c5d1539d620ea5c00bf3075365b3f56f00c3c615fed2c36ac00bbe8d97e127e72200c1259f17cae68c200b76aadeda826c3000b925eb1bfb836a500addf5b96ac9faea⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨535,98690,0xbb90a0db3e7b53e00bb9cc1cd81de0bb00bba4b90aef14c9000b90251ddb29228600b927b943de5bb7100b93d0932673101a00b182ba158e0abe300b380667d43f2e1b00b3f53163572cd3400c3faa0ab29273a000bf5be86adebddd400c341aebb81408bf00bdaa8f53f88ffab00c1657037b098bd500bbaa265cfc977e200bf4ade97cbb6d3400b94a8f55e6a846300bb97b63b26e626800b51e55e1a6fed9d00b3cb10d4b9283bd00ab66f27a2bb174f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨327,99611,0xb90292323137ce400b909844da5315a60000000000000000000b5614326314ae4600b58eec52b487a9b0000000000000000000af350b14e5f0f4500b1121100729de1500c147c512f30960a00bbbaab8e03dd77300bf9d2a8cfa3358700bb0dd5a93dda7c600bdcae63ce7651d900b90e59b73766ad700bbb0a0862d595d500b5ad44c7477602800b91d9e268d07a1300b1782f5e8c9aa8100b136c0e4d11e0bb00a7c15e7327f84d3⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨382,99736,0xb556d2f37adebfc000000000000000000000000000000000000b1f4d91ec62ee0a000000000000000000000000000000000000ad09fd5ab6210df00bda87b4983824c600b91c3cbdff9d3f300bd0b9df3380af6800b75b155aec4145600bb2a65912ccc50900b55da82c4b746dc00b91afc680a5318d00b313cd0a425640100b57519c295e51de00adadff79e95efbe00ad89790636a724300a501b90c04f87cf⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨459,100071,0xbb168a607482e5500b57118a0c270cc300b95da3ba267047400b3c053724ca267d00b7828325a6c672d00b1bdf467c4ec52100b56690899c5bff900af4f874017ddcfc00b1bddb52f49924a00a9bc09ab0c48acd00a9ca7a025b8d47700a10ad73b77caaaf⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨327,101316,0xaf033ee33ae677900af0b22cd3f3e00f00af10516c6f3128500ab3f748a74943c200ab6ee6a9bcb54a400ab89ef5b95d988286a3b189b707e0b3000a5bd43cb32bca3b00a7235c242e2e5b300b76d91e4b12d52500b1dcac1d63b12f500b5c3f1312a194df00b11c6aea09dae2b00b3e82362180299600af13d93dfca527700b1b4d94c5b2ee9600ab9b16fb82742f000adfefa004c0392600a74d6bf7225a7b700a710439f95e6a28009d8d0427adc3113⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨298,102325,0xab49c98860bc4b400ab52cad632d779c0000000000000000000a7af33fb36dfcd500a7e876be27185810000000000000000000a16caaa8794010000a34117ab4f68d3c00b3d24b3268ae34a00af2c62955766db300b31dde12b9dffd800ad63e9411c1c2ab00b133f9fe64d22d900ab590f40cc656fc00af184ce4f2a55b200a90744e71456b9300ab6232694030c3a00a3b89ab483a66de00a37a7dbf4915d29009b05ae5b79c0395⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨357,102505,0xa7b03d9c1d31c96000000000000000000000000000000000000a530937b2abcac10000000000000000000000000000000000009f3dff3ca0f4db800b129f3f39d8b06500ab7cd9dab3b0a3300af6d5250ad4b11a00a9c3e584a67d70a00ad8b4756dff5b1200a7b9037d4aee25f00ab6afc888244a9900a550197ff57062200a7cea17233d2c62009ffced5bf668428009fe51ae0cdf1ef7009732a577cd0a316⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨427,102745,0xad8240a2e8ff6e300a7e905568b2841a00abd8252dad525c600a7211c1588b0b0d00a9fbd4e5a777b9300a5179a7cf0ee1a600a7ca5c30b3f987400a19946e4731981500a5160f591aeac75009d0c0228c968d4b009d1fba0c7a23f50009346336bdb4446b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,103809,0xa145a772a07a89b00a14f8c540a6519200a1560bda0d39c89009d8a91a663864e1009dc471788a2f58f009de56b52cf9386386970f79b5efddba7009911574057f56bf0099644e03125566a00a9f720bfc923a6600a539ebb0383c75c00a92f9b389ed8be300a36db30c4713cc100a74038b4d04766800a15a7932fcd38d900a5185945cb729f1009dfa58386ee470700a143024af92f22f009997144f6ea25a300995ff2588716298008ff0e20247b6d07⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨274,104592,0x9da1287c0d1e5c5009dac769dbed209600000000000000000009b0d57b2231523d009b3076532ac09a8000000000000000000093ceaf2e4fe53ea00959054fb711060200a7403c1cbd032fd00a18b8a31b5109e600a580567034012f0009fcad9d2de081d100a395ba77e5d8ba8009db454c9aa4d5e900a16aa78eea96b93009b47cef1ef50b1c009dc487008a89ebd009710bb923ada1cb0095eefef0918a15c008d4c3a6fd87c665⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨331,104568,0x9b13e24435b8ad200000000000000000000000000000000000097809e2402eda420000000000000000000000000000000000009197615be4ee82300a39a81628ed19b9009df7bb68f5fa2de00a1edaec0e22038e009d253c86597fb8a00a1065261769f6de009b196a5ab5a82de009dda45c26e17be20097a788c00416f8a009b2b1afe467190a009340d42d7f267d2009341d074879d42500898ba595efac32b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104661,0xa10bacd31f20267009b45bb021874f3e009f4167a34f9935800997a7e36bc8afdd009d541b043f8d197009768a4514f5b435009b2ecbac7d543cd00950567be29a315700976cc215b0df62c008f59b2cde0dcc39008f825f8fa70fb0500858cd4e24c137c6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105304,0x93acfa1614df6ec0093b931c74a51fbb0093c1590b03d8a8700910783d7665164700912b2ae875fa7a900913f52a09faaf0e0089668c0118d3d8a008b7a73738afc611008bde3e0e3754e42009d5a4546e66cd970097a4580e1cc22df009b9c442a6a835000095e34916a01d3ba0099ae3d183092e150093c6bf4b8435c63009775fd029e17bb200914bfd429cfaa530093b1075846ece7e008d0ec46f98180dc008bbd7d6bdcd049600832d82d2ed0513b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105514,0x9109691c8e02a78009110929596d003800000000000000000008d5397da8b9f62a008d7ffc1da0d09b5000000000000000000085cc053c6b77d830087dc9bb3634151b0099a6d21b34123d20093fffe47b118c2f0097f650a2ba217eb0093260ad68f0d144009706cf84864e2bd0091157a7b13af3280093d1c2a865487b9008d9d061a51d3c1900911ebf16a0eeaeb00894a8f373c72de60087a1d0cff29a135007b510a33babfcde⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105343,0x8d3ff9b9d976f2900000000000000000000000000000000000089a8254b255370b00000000000000000000000000000000000083028e00da805780095f1bca6b5735b600912d331676cbb7f0095282bfd1abba87008f5ac45d0b74ab50093366835e88892a008d46c912e94899b00911254c99bc4b630089d8cca59dc91a6008d4575a8c99f8ae008525665cebc8c1b007ff4745cf78012b0073f699e7e3147cc⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105810,0x9322f7b0ba2f803008d5f79d671bd90a00915765137b52884008b902c50a091589008f60ca2af3fa5a700896d9bf7bc3a80d008d28a320304886a0085dc53e7ee11be60089304b6bfc3a2ff007f30f2c54dc97340077e6790ab90056000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107911,0x854ebe566229b0300855fa5cc84e79d5008569380589272bc00811e9b926ed742c00816fc0dde5650f0008197b3f3048daed007578ce8fae2d69c0079ccc738d4ddaf4007b3b6583de84b7d008f46e7f82df933f008987a851e96a231008d778d88fe9de3c0087af406850249e5008b6e92461a1702600856fbd8dbdf5e90008917d3d38b86b720081b0f0ed6521a5f0083c276487ae2066007b6da70366058ca0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110733,0x8144e00daad7584008154073c8d8964a00000000000000000007d105a2dd586b50007d5ecfa8f65d4e40000000000000000000711bd3b0d365a830075db23dd52ab483008b540204b498143008592ecf9947477800897baac838d46230083add57d5f98af3008765bfb7a15f2e600815e15ca130e91c00850a4ce8889180f007d8f2d377e37400007fd07f33bad6c960077790ca0b0e0ac90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112692,0x7d3c2c06c235a670000000000000000000000000000000000007921fb52fe932170000000000000000000000000000000000006d24ac6731d31fb00874e147128d9dce008188ef9d68db8d700856e8f1a8af045b007f9b8ab8a4e80b1008353231374ee665007d47f87a3508a4d007ff3cf4cd973bcc00796933de93c5189007bc091448a090b600731c02711a25ca40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114005,0x833d2809f1bf4b5007d732b2d18019ca00815783ef940dfb1007b7f16594715ee3007f37b3b8c6925ea007928af8ee6edb40007bba8127847bc57007522b72a7701ff700776668b9eca6add00695de26761dc2810000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 458655603374219491553959937614782097869262329521484584023952021

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
