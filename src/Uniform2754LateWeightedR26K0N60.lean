import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,60,26⟩
def factors := Factors.ofNum 4280 5233 4452

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d348b37b4161ca100d348b37b4161ca10000000000000000000d548b37b4161ca100d548b37b4161ca10000000000000000000d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨55,65538,0xd5d09cffb4f77a0000000000000000000000000000000000000d72e99d85996570000000000000000000000000000000000000d760ae4cc97f21800d90e390c7ec9e9b00d506997a5748f7400d968adf28f4e86500d55ea5493d2aca600d9e0e0deb51864900d5d11eb5922d9d300db3faadc0f64a3d00d7303cafef342b200dba0e86794c832c00d76cce4df598b1a00dbbb4b7bfff364000d1d09da14712c43000000000000000000000000000000000000d7247005005f55e000000000000000000000000000000000000d77cb0fd182e0ab000000000000000000000000000000000000d7ba91550875f5f00d578a6c9df137ad00d54ac4580ac8c3200d5f6b0ea7abd3a500d5b99039165dc4c00d74ef6c3ce77e1900d724c2e0b4d653100d7bcbd98fbe80bf00d77ec818a5c3fe700d9201639883f2df00d7ca0ef887dd5ea00d91e8168f7b839100d1faaa707b1e417⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨156,65538,0xd7a07e227890fd900d757d059bd629f600d7c503bf47a703400d772fcf04a7cf2a00d7d99a110efb37700d778b72d2d8ffaa00d7cb532cf861bd500d7540123c57b50700d76678b96b09cd500d5727fbf04ade4500d35bfbf445b15d500cf65ae21c2b640e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69066,0xd5eaf08dbb8b17100d5f19adad321f7f00d5f5fb812b7595a00d528179f815aad000d54021b3bd0f3e400d54dd4365e827b900cf5894b4dc040fc00d17f9a96086964100d1f24b60a537bc700db85c0255ea895c00d7550187d16e21b00db67dfae6896dae00d7360d0ed446c0e00db34d5aca175e5300d5f8f6feea4bd1300d9d5e80b5b1af2900d55685516c92cbe00d90e5bddb64c6fa00d31c3e368f59add00d358fb2f83c50c400c965435e4612a3800d5e8002af68bb5000d5eeaa780e2295d00d5f30b1e667633900d525df68295daa700d53de97c65123bc00d54b9bff068578f00cf4e58de9062e5200d17a7caae298cea00d1ed2d757f6727000d91599f58bc80de00d753278d4a2590e00d901171f5f392d100d7345702134d9a200d7ba7ea188816ed00d5f6069c254c6f200d751f5b574ecf5e00d5544d1a1495c9400d5856491cdc42f900d319af40fc7163200cfcb34114e99b0200c94fdc621526754⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨608,76316,0xd3e2705a877cc5300d3e962ff6e10ff70000000000000000000d1f97983f03339a00d3109fd202f3f980000000000000000000cbf152d14668e5b00cdf450ceb10992d00d9fa3e82b2b4f0d00d5ab8d896aa7e4600d9a4bd5322cf97400d55c0da9a6a1ccf00d93fd603d2267a000d3ee2d106b72a1200d7a87d2c41f6ccf00d31daf31fef367a00d598b6ad81966fc00cf5f03fc4c7d0f500cddf69fbd46f91600c5a622599d785540000000000000000000d3dbd1abdd2863700d3e2bb9db5ae80b0000000000000000000d1f030f0d5e74a000d30be4c186f4c5f0000000000000000000cbcbbdda2224aa500cddff2d8f6b824700d76b07c33c2767a00d5a69ea7367cb0500d72ee0e73efd82100d557d6659d69c3600d5cdd6121a423d000d3e77fc16c0004000d533d4e3151402c00d318e5ad69195fb00d3294661db4aa4400cf54598a378f04200cb50780ebad03e500c5570c8d0d16d15⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨486,81547,0xd18e360c5889777000000000000000000000000000000000000cf7bcabe35e9cb4000000000000000000000000000000000000c99e26a1d21aba100d7f78b9bdb044a700d39efa6928e483100d7864764cc1c46c00d339abf88fad36600d7108b7821b732700d1936438f65d44500d54580dc9e6178700cf96ed67ca0e83a00d30c1b710f6652d00cb747b05545ec0b00cb1fd2a6093289800c1a0846ba83df71000000000000000000000000000000000000d18427647e2b5f3000000000000000000000000000000000000cf6e860626b8bd3000000000000000000000000000000000000c96f8fb6cc210c300d56abd3030fc7f600d396ce65d16703d00d51a6ad6268c53400d332f4168059c2c00d38bc88865b118d00d189467d3c09b2400d1db503ed84aff000cf895be1ae26f1a00cf89a2247ee927500cb5a868908c752900c79804f6931078b00c14fd3b43152440⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨440,85782,0xd32f43e1df53f7900d14891fad04f33500d1bfb472e652f3900cfd2a750a75f7b700d124b44eb3de8f700cf11a69f784ef1300cf4072bfee74d5d00cbdc93c1eb821cd00cbc8f8fde87d1e400c722e1691799db600c3c837a4e4a48e200bd12ca20f63e5a4⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨303,89626,0xcb3ef364efbc5a100cb48a259e9f35bb00cb4efe7590e449100c799fd93295484100c7dd61aa12b11b900c901e3d5b4b773776bfc383d60d6b3c600c30f1cbb57a149f00c3692806e4f152100d3255b3d263233b00cdd1bd96ca1a29d00d198de54a34be9e00cd3924e53bfbec000cfef68b5c21339300cb5353ada6fce5f00cde65042ccde00100c90e12b81dc25c100cb202f11b8a229b00c3a0439c8452d8f00c1e6804235f697500b98ce0f3ed67af300cb3fbc63d1d0de000cb496b58cc07dfb00cb4fc77472f8cd000c79b71a914f4bf100c7ded5bffe5156900c9029de0aa8790f76bfcc2ef4393c41600c31087ef0117e9700c36a933a8e67f1800d17b439d97af74500cdd2b540f5f0d5100d109ed6c2df09dc00cd39cded42c71aa00cf43e6d2a56cee100cb541cac891169f00cd41447a6909e8f00c90eccc3139279a00c985fc2b9d7fb9000c3a1aed02dc978700c14582e1063d13c00b990e7b35e1febb⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨416,92490,0xc780586197fe0f400c78b6a420bc02be0000000000000000000c3ff2d10352b29b00c5268000564bcd40000000000000000000bd7b2abdda8be4d00bf732e0aea7bc4d00cf795056d880b3700cb27b58829ce01700cdfdb712e8d8b8e00c980f43e003169b00cd2b531017c08d100c7931e79a9ed62c00cb228b601ad4d2600c5406d53369740000c7750d9fc90c60f00c105f0d8fb1914f00bf5024ac1b1027800b705dee15429d050000000000000000000c78201ead2973b100c78d18712a4884b0000000000000000000c500bcab0127b4b00c527b50d83952c80000000000000000000bd79bab4d0b1acd00bf744cd8d940b5800cde8e4b5560048d00cb28f2e2a0d045f00cd4c4ad92ef92be00c9828fff7d1c64300cb880b327feabcf00c794cfd37287d4d00c97f9ccfd8d20e300c541abd754d1d5900c5f324361874b8c00c106a27bb276df200bdc4f8b575ae8f000b5f4d54f7339d3c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨459,93730,0xc3d62992a3710dd000000000000000000000000000000000000c1530a99d4ad297000000000000000000000000000000000000bb428b21966ff3300cbcbe9158fb60be00c76676954922d0e00cb3318d9e78e0ba00c5cdb8e1552c13a00c965eb4df32e46000c3e09d78658307500c75c34d0c2d16b500c17bfb172eaacb300c3c73d7e68ef55d00bd1996185a3febb00bb9b807de2b142000b32b36865e397c7000000000000000000000000000000000000c3e1e5c471514d2000000000000000000000000000000000000c15d261dc5d261b000000000000000000000000000000000000bb548c2977b97a100cf05df23aae824100c76eb761b751f6d00cd5db864e5f97ab00c5d85df7e82a2e100cb97989e9cd6c9f00c3ec62372ae990700c98c89055c5b8bf00c1863047277ce8c00c703365fae37e6e00bd238edff39740300bdd49dab5b8fec200b325fc3bfc25e89⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨975,94194,0xcb39714d723543500c3bed62721c69bb00c9a06dac64e7d6600c31eaacff4b62fe00c7e1b993afd5e2700c128c13f71f001400c5ccf420f68d4a700bdc7547c41d4b1600c31f267c60c71b200b927b5a76197a9200bb0449f91a4dc3200af584991215dc72⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨587,100020,0xbd7526194d451df00bd81212737cad7d00bd88ff81bbe8a5e00b9c2e24d4727a3800bb0497b2b0f1ca000bb189ef287083ce00b32c5f1dd9ea28900b531fd4858636a300b591a3f6cc1129b00c5f42674d03f9cb00c156044fd4c0ff700c5387e625c70c7e00bf9b9c8675d2fa400c352d5bc9481d2100bd8e5bdf53ff51800c12df93bba414fa00bb255484161887800bd599b14b62f36100b5cc2e04531c55000b5583f5ef71648d00abfd9f9f63b887d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨311,101138,0xb9c808cacc858cb00b9d53bdf7fd8ffb0000000000000000000b724b24e0ea5b7f00b74e37e72e726270000000000000000000afd1e00385d80ca00b1a7695be24f82900c333d5ca06cc37300bd9d2ce690ec1a000c17d29a969a4a5d00bbed8e7532c63c900bf9c842da1576dc00b9de6d621ec96e600bd76e68a06a299800b769dad94ddeb0900b9d2ebbb0ad7fcf00b32681d16f5eb9e00b1c4d22728eb18300a933d344c4cbe7f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨365,101281,0xb7200151a20384e000000000000000000000000000000000000b3901aae01bec84000000000000000000000000000000000000ad850eeaace33a800bf79bcd7a3eb9fe00b9f6eb2db1fc5f400bdd3fc9db0eef2800b92d0f291bc160000bbfd4a64fddf98900b72638207a5236200b9d3cf87d081b0800b3bcce22d7fb42800b72661fe9a8641700af43f030aa4c40600af0fab9d355e71b00a55621ecbf7f914⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨435,101475,0xbbd71323ad485b700b7369d8292ace0800bb230df0a7059cf00b572c1c867f1f0300b93af7aab344fb700b3671800bc6890800b71c1e14920205a00b1038fb8ee82d4800b3529394077a38b00ab3e4b2c527d73200ab33744c5168c9200a154a8c24d3626e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,102553,0xaf909b3d9ef333c00af9d5035d8c307900afa5a8aaf1b1fae00abda49c2b012e3600ad11d9004a35de500ad26c2c859ee3b976a52c708b769b11100a7385dfd1311b2d00a79ae5ae8b0b6dc00b9277cb65f34e8600b37ff8b1214644900b7685163a8926d200b1c33323e5de04c00b57dd22ebcef0c400afab5838cce17ca00b34ce74bf3bdf1b00ad340819b25a5b300af74a259074716700a7d732cac04e62100a76f54b36d7c623009dffb4e1c87ad46⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨267,103389,0xabec2db759b35ce00abfa4a452243a590000000000000000000a93626165306ddd00a961a510e5d64f90000000000000000000a1f2b30c6f61fb400a3ba4758def8e9e00b56966a74058f5b00afd0d6d2f25479f00b3b5f0d1652e32a00af0fc12ce43e2fc00b1d015e8d19109300ad020efa8e10c5500af9d1902f41961300a97e97475ccd02a00abf832b18955ed900a5322a7a8a8295500a3f41a896b09266009b4ca262c585601⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨328,103402,0xa938b38085343d8000000000000000000000000000000000000a5abc9f7f93f88d0000000000000000000000000000000000009fa88725e5b66c400b1bc5d0ddae2d9800ad1bebbb89d0ee100b10db8786ceda8900ab4d1f1dd446cff00af1fc7a8324b1f500a93f6192751de7800ad036d9597a851200a5dacb8d9de1d1600a94196a9e968cb500a1589adcb26ddbe00a1355d0517386c000977af1b826d054a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103474,0xaf15e5f9c1a785d00a96038ec3718db700ad50eeb963af08600a79c9e6a4e8a2f000ab66262c6108f1800a588fc633b973c400a93e1038d900ebb00a318bf3aa94158300a577e73f3c639aa009d5eb6d8844e7cd009d633bea7413e0d0093687180962c82d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104096,0xa1abd044f551ac700a1b92077a9b64b800a1c202ed6f630fd009df3e6e711c030d009f203dd7aeaf155009f35e3563a064d60095b1bb1a576fd6f0099368009b98badf00999bbd4d2b4016900ab4ee3d9ae876fd00a5a6bbc7a26b23800a991aa58118577300a3e893527c5d7e100a7a2fd80a62085f00a1c7e5256ad360900a567be13674395f009f437de585ea4aa00a18bed9b0f2f5280099dbf334e86c14f0097e7221b93dab40008b8e5359c13d6c3⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104708,0x9de22ed6481ba59009df0e7bf9b6e50300000000000000000009b1e8277dde2721009b4baa19a97548f0000000000000000000917930b9c27bbc90095438105308520500a7796c91ae8587800a1daafd7f0a158600a5c23df085af1a600a110ff0ef12acbb00a3d44ec7a12252c009dfb028c6422b5500a1961a2228ee51c009b69447b15ff1d1009dd2b7f767db2090095f16455be4fa5b009115b49c10381750083e7235ad3587fc⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104954,0x9b1096b799e3c7a000000000000000000000000000000000000974d7a5c38181e40000000000000000000000000000000000008d7a829c6529de900a3a4ff0f249af19009f0876ca2af640600a1f4b999e551668009d2f345e61f3c6f00a1031b29fe05c56009b171e5e3cb02e3009dbb7dcecf7e26500977c24e478923940099e4bdebbe3ddd700917a1570f92a1510087c296d3421a24e00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105801,0x9fce282ab87078b009b215770347d2e9009f0fa0e37f9bf18009946c9135fe9b42009d124f962cbe35a009721c42d83983120099bb5ee4e9c070500935c322602bbf00009598eaba466aec70089b7e5d313dd6410000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108205,0x91e24c8071da0860091fd1806695e78500930621f46708a71008d6145097860486008dd7e79ec9abd67008f0927d05d166c500810fc72bf13b63800854c57fbc5a8a2d0085c6f83aaf1dac8009be420e6273831100972c3a14f954d98009b1400f88de52ec00954671b0142e2c6009906e98f4de74db00930b4d279a6707a00957aad4d17908c4008f1b9acaff27417008fea86713950819008707bb8fd29854a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111479,0x8da5ef87bdb5f9c008dbcb1b35ca8e1c00000000000000000008918eb21d6424b800898620a194cff6e00000000000000000007b996df01ccd8b0008156b3d22b4930d0097d1c5a625ce90a00931d2a0c6abb943009700c79fc463b2b00912a70bf3a390140093d3b6c706c27a8008dcbc6b9fca2b4c009142de6e6d195540089c95d4ada322d0008bc293845a6540000830ff3f02578be20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114116,0x896e57a5a594e9e0000000000000000000000000000000000008508275376267dd00000000000000000000000000000000000077a630dbb93d03a0093a1f78b0adf095008dfa984050f73480091c1a90587ce82d008d020d6b66de9d1008f8db3dc29113ea00897ee39d4731794008d0c562c892463900856619fd8c0551e00878cc31250e95ed007d99b160bc5286c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116070,0x8f654fa9862f8470089add7b9e3872d8008d795529183ff180087acd3d04d50a0f008b453c64fccddc300853289e78b350580087a6381a46eff28007ff06fcdff4284e00832a87ae749f8f70073f8b82f5107a700000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 157492063431592663273684655859704276165741138436782399878940551000

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
